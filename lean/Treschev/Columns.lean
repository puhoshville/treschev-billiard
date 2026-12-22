import Treschev.Averaging

/-! Lemma 1, step 3: pointwise bounds for x^N and its a-derivatives, and the Gaussian integral. -/
open Real MeasureTheory
namespace Treschev

theorem pow_sub_bound (x c : ℂ) (r e : ℝ) (hx : ‖x‖ ≤ r) (hc : ‖c‖ ≤ r) (he : ‖x - c‖ ≤ e) (N : ℕ) :
    ‖x ^ (N + 1) - c ^ (N + 1)‖ ≤ (N + 1) * e * r ^ N := by
  have r0 : 0 ≤ r := (norm_nonneg _).trans hx
  have e0 : 0 ≤ e := (norm_nonneg _).trans he
  induction N with
  | zero => simpa using he
  | succ N ih =>
    have : x ^ (N + 1 + 1) - c ^ (N + 1 + 1) = x * (x ^ (N + 1) - c ^ (N + 1)) + (x - c) * c ^ (N + 1) := by ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    calc _ ≤ r * ((N + 1) * e * r ^ N) + e * r ^ (N + 1) := by gcongr
      _ = _ := by push_cast; ring

/-- First and second a-derivatives of x^(N+2), where |x'|,|x''| ≤ e = ρ M sin² b and |x| ≤ r. -/
theorem second_deriv_bound (x x' x'' : ℝ → ℂ) (r e : ℝ) (N : ℕ)
    (h1 : ∀ a, HasDerivAt x (x' a) a) (h2 : ∀ a, HasDerivAt x' (x'' a) a)
    (hx : ∀ a, ‖x a‖ ≤ r) (hr : r ≤ 1) (hx' : ∀ a, ‖x' a‖ ≤ e) (hx'' : ∀ a, ‖x'' a‖ ≤ e) (a : ℝ) :
    ∃ D' D'' : ℝ → ℂ, (∀ a, HasDerivAt (fun t => x t ^ (N + 2)) (D' a) a) ∧
      (∀ a, HasDerivAt D' (D'' a) a) ∧
      ‖D'' a‖ ≤ ((N + 2) ^ 2 * e ^ 2 + (N + 2) * e) * r ^ N := by
  refine ⟨fun a => ((N + 2 : ℕ) : ℂ) * x a ^ (N + 1) * x' a,
    fun a => ((N + 2 : ℕ) : ℂ) * (((N + 1 : ℕ) : ℂ) * x a ^ N * x' a) * x' a
      + ((N + 2 : ℕ) : ℂ) * x a ^ (N + 1) * x'' a, fun a => ?_, fun a => ?_, ?_⟩
  · have d : HasDerivAt (fun t => x t ^ (N + 2)) _ a := (h1 a).pow (N + 2)
    exact d.congr_deriv (by simp)
  · have d : HasDerivAt (fun t => ((N + 2 : ℕ) : ℂ) * x t ^ (N + 1) * x' t) _ a :=
      (((h1 a).pow (N + 1)).const_mul ((N + 2 : ℕ) : ℂ)).mul (h2 a)
    exact d.congr_deriv (by simp)
  · have r0 : 0 ≤ r := (norm_nonneg _).trans (hx a)
    have e0 : 0 ≤ e := (norm_nonneg _).trans (hx' a)
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_pow, Complex.norm_natCast]
    have k1 : ‖x a‖ ^ N ≤ r ^ N := by gcongr; exact hx a
    have k2 : ‖x a‖ ^ (N + 1) ≤ r ^ N := by
      rw [pow_succ]
      exact (mul_le_of_le_one_right (by positivity) ((hx a).trans hr)).trans k1
    calc _ ≤ ((N + 2 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) * r ^ N * e) * e + ((N + 2 : ℕ) : ℝ) * r ^ N * e := by
          gcongr <;> first | exact hx' a | exact hx'' a
      _ ≤ _ := by
          push_cast
          have : 0 ≤ ((N : ℝ) + 2) * e ^ 2 * r ^ N := by positivity
          nlinarith

/-- (1 - s/4)^N ≤ exp(-N s/4). -/
theorem pow_le_exp (s : ℝ) (hs : s ≤ 4) (N : ℕ) : (1 - s / 4) ^ N ≤ exp (-(N * s / 4)) := by
  have h : 1 - s / 4 ≤ exp (-(s / 4)) := by linarith [add_one_le_exp (-(s / 4))]
  calc _ ≤ exp (-(s / 4)) ^ N := by gcongr; linarith
    _ = _ := by rw [← exp_natCast_mul]; congr 1; ring

/-- Polynomial factors are absorbed by half of the exponent. -/
theorem absorb (y : ℝ) (hy : 0 ≤ y) : (1 + y) ^ 2 * exp (-(y / 4)) ≤ 256 * exp (-(y / 8)) := by
  have h : 1 + y / 16 ≤ exp (y / 16) := by linarith [add_one_le_exp (y / 16)]
  have h2 : (1 + y / 16) ^ 2 ≤ exp (y / 8) := by
    calc _ ≤ exp (y / 16) ^ 2 := by gcongr
      _ = _ := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have h3 : (1 + y) ^ 2 ≤ 256 * exp (y / 8) := by nlinarith
  calc _ ≤ 256 * exp (y / 8) * exp (-(y / 4)) := by gcongr
    _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring

/-- p_n ≥ 1/√(4n+1). -/
theorem p_lower (n : ℕ) : 1 ≤ √(1 + 4 * (n : ℝ)) * p n := by
  have := p_ratio 0 n
  simpa [p] using this

/-- The Gaussian integral over a quarter-type arc: ∫_{-π/2}^{π/2} exp(-N sin²b/8) ≤ C/√N. -/
theorem gauss_arc (N : ℝ) (hN : 0 < N) :
    ∫ b in (-(π / 2))..(π / 2), exp (-(N * sin b ^ 2 / 8)) ≤ √(π / (N / (2 * π ^ 2))) := by
  have hc : 0 < N / (2 * π ^ 2) := by positivity
  rw [← integral_gaussian]
  have le : (-(π / 2)) ≤ π / 2 := by linarith [pi_pos]
  rw [intervalIntegral.integral_of_le le]
  have i1 : Integrable (fun b : ℝ => exp (-(N / (2 * π ^ 2)) * b ^ 2)) := integrable_exp_neg_mul_sq hc
  refine le_trans ?_ (setIntegral_le_integral (s := Set.Ioc (-(π / 2)) (π / 2)) i1 (Filter.Eventually.of_forall fun b => (exp_pos _).le))
  refine setIntegral_mono_on ?_ i1.integrableOn measurableSet_Ioc fun b hb => ?_
  · exact ((by fun_prop : Continuous fun b : ℝ => exp (-(N * sin b ^ 2 / 8))).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  · apply exp_le_exp.mpr
    have j : 2 / π * |b| ≤ |sin b| := mul_abs_le_abs_sin (abs_le.mpr ⟨hb.1.le, hb.2⟩)
    have j2 : (2 / π * |b|) ^ 2 ≤ sin b ^ 2 := by
      rw [← sq_abs (sin b)]; gcongr
    rw [mul_pow, sq_abs, div_pow] at j2
    have : N / (2 * π ^ 2) * b ^ 2 = N * (2 ^ 2 / π ^ 2 * b ^ 2) / 8 := by field_simp; ring
    have := mul_le_mul_of_nonneg_left j2 hN.le
    linarith

end Treschev
