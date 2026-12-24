import Treschev.Averaging

/-! The Gaussian integral over an arc and the lower bound for p_n, used in n dimensions. -/
open Real MeasureTheory
namespace Treschev

theorem p_sq_mono_step (n : ℕ) :
    p n ^ 2 * (4 * n + 1) ≤ p (n + 1) ^ 2 * (4 * ((n : ℝ) + 1) + 1) := by
  have h := p_succ n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : p (n + 1) = (2 * n + 1) / (2 * n + 2) * p n := by
    field_simp; linarith
  rw [e, mul_pow, div_pow]
  have key : (4 * (n : ℝ) + 1) ≤ (2 * n + 1) ^ 2 / (2 * n + 2) ^ 2 * (4 * (n + 1) + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key (sq_nonneg (p n))]
/-- Dividing by the diagonal costs only √(1+4k): p_n / p_{n+k} ≤ √(1+4k), uniformly in n. -/
theorem p_ratio (n k : ℕ) : p n ≤ √(1 + 4 * k) * p (n + k) := by
  have mono : p n ^ 2 * (4 * n + 1) ≤ p (n + k) ^ 2 * (4 * ((n + k : ℕ) : ℝ) + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans ?_
      have := p_sq_mono_step (n + k)
      rw [← add_assoc]; push_cast at this ⊢; exact this
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hq := p_pos (n + k)
  have hs : √(1 + 4 * (k : ℝ)) ^ 2 = 1 + 4 * k := Real.sq_sqrt (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, hs]
  push_cast at mono
  have : p (n + k) ^ 2 * (4 * ((n : ℝ) + k) + 1) ≤ p (n + k) ^ 2 * ((1 + 4 * k) * (4 * n + 1)) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _); nlinarith [mul_nonneg hn hk]
  have h5 : p n ^ 2 * (4 * n + 1) ≤ ((1 + 4 * k) * p (n + k) ^ 2) * (4 * n + 1) := by
    calc _ ≤ _ := mono
      _ ≤ _ := this
      _ = _ := by ring
  exact le_of_mul_le_mul_right h5 (by positivity)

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
/-- (1 - s/4)^N ≤ exp(-N s/4). -/
theorem pow_le_exp (s : ℝ) (hs : s ≤ 4) (N : ℕ) : (1 - s / 4) ^ N ≤ exp (-(N * s / 4)) := by
  have h : 1 - s / 4 ≤ exp (-(s / 4)) := by linarith [add_one_le_exp (-(s / 4))]
  calc _ ≤ exp (-(s / 4)) ^ N := by gcongr; linarith
    _ = _ := by rw [← exp_natCast_mul]; congr 1; ring

end Treschev
