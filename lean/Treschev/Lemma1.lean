import Treschev.Circle
set_option linter.deprecated false

/-! Lemma 1: the averaging operator is diagonal + small, uniformly in n, and hence invertible. -/
open Finset PowerSeries MeasureTheory
open scoped ENNReal
namespace Treschev

/-- Matrix of the averaging operator: coefficient of (zw)^j in ζ^{2n}·e. -/
noncomputable def P (ζ e : DS) (j n : ℕ) : ℂ := cf (ζ ^ (2 * n) * e) (j, j)

variable {ζ e : DS} {ρ ε : ℝ}

/-- Averaging a monomial over the half circle. -/
theorem int_exp (t : ℤ) (ht : t ≠ 0) :
    ∫ b in (-(Real.pi / 2))..(Real.pi / 2), Complex.exp (((2 * t : ℤ) : ℂ) * Complex.I * b) = 0 := by
  have hc : ((2 * t : ℤ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (by omega : (2 * t : ℤ) ≠ 0)) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc]
  have : ((2 * t : ℤ) : ℂ) * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
      ((2 * t : ℤ) : ℂ) * Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) + t * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]; simp

theorem mono_exp (p : ℕ × ℕ) (b : ℝ) :
    Complex.exp (b * Complex.I) ^ p.1 * Complex.exp (-(b * Complex.I)) ^ p.2 =
      Complex.exp ((((p.1 : ℤ) - p.2 : ℤ) : ℂ) * Complex.I * b) := by
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- The average of the torus restriction is the diagonal coefficient. -/
theorem average_Tor (ρ : ℝ) (F : DS) (j : ℕ) :
    ∫ b in (-(Real.pi / 2))..(Real.pi / 2), PowerSeries.coeff (2 * j) (Tor ρ b F) =
      Real.pi * ((ρ : ℂ) ^ (2 * j) * cf F (j, j)) := by
  simp only [coeff_Tor]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun p _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
  rw [sum_eq_single (j, j)]
  · have : ∀ b : ℝ, Complex.exp (b * Complex.I) ^ j * Complex.exp (-(b * Complex.I)) ^ j = 1 := fun b => by
      rw [← mul_pow, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_pow]
    simp only [this, mul_one, intervalIntegral.integral_const, Complex.real_smul]
    push_cast; ring
  · rintro ⟨a, c⟩ hp hne
    have hp' := HasAntidiagonal.mem_antidiagonal.mp hp
    simp only at hp'
    rw [intervalIntegral.integral_const_mul]
    have h2 : ((a : ℤ) - c : ℤ) = 2 * ((j : ℤ) - c) := by omega
    have h3 : ∀ b : ℝ, Complex.exp (b * Complex.I) ^ a * Complex.exp (-(b * Complex.I)) ^ c =
        Complex.exp (((2 * ((j : ℤ) - c) : ℤ) : ℂ) * Complex.I * b) := fun b => by
      rw [← h2]; exact mono_exp (a, c) b
    simp only [h3]
    rw [int_exp _ (by intro h; apply hne; ext <;> simp <;> omega), mul_zero]
  · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (by ring)) h

theorem integral_cos (n : ℕ) :
    ∫ b in (-(Real.pi / 2))..(Real.pi / 2), Real.cos b ^ (2 * n) = Real.pi * p n := by
  have h1 : ∫ b in (-(Real.pi / 2))..(Real.pi / 2), Real.cos b ^ (2 * n) = ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (2 * n) := by
    have := intervalIntegral.integral_comp_add_right (a := -(Real.pi / 2)) (b := Real.pi / 2)
      (fun x => Real.sin x ^ (2 * n)) (Real.pi / 2)
    simp only [Real.sin_add_pi_div_two] at this
    rw [this]; congr 1 <;> ring
  rw [h1, integral_sin_pow_even]
  clear h1
  congr 1
  induction n with
  | zero => simp [p]
  | succ n ih =>
    rw [prod_range_succ, ih]
    have := p_succ n
    field_simp
    linarith

theorem cont_X (ζ : DS) (ρ : ℝ) (N : ℕ) : Continuous fun b => PowerSeries.coeff N (Xb ζ ρ b) := by
  simp only [Xb, coeff_mk, cs]; fun_prop
theorem cont_E (e : DS) (ρ : ℝ) (N : ℕ) : Continuous fun b => PowerSeries.coeff N (Eb e ρ b) := by
  simp only [Eb, coeff_mk, cs]; fun_prop
theorem cont_mul (f g : ℝ → PowerSeries ℂ) (hf : ∀ N, Continuous fun b => PowerSeries.coeff N (f b))
    (hg : ∀ N, Continuous fun b => PowerSeries.coeff N (g b)) (N : ℕ) :
    Continuous fun b => PowerSeries.coeff N (f b * g b) := by
  simp only [PowerSeries.coeff_mul]
  exact continuous_finsetSum _ fun p _ => (hf p.1).mul (hg p.2)
theorem cont_pow (f : ℝ → PowerSeries ℂ) (hf : ∀ N, Continuous fun b => PowerSeries.coeff N (f b)) (n N : ℕ) :
    Continuous fun b => PowerSeries.coeff N (f b ^ n) := by
  induction n generalizing N with
  | zero => simp only [pow_zero]; exact continuous_const
  | succ n ih => simp only [pow_succ]; exact cont_mul _ _ ih hf N

/-- Difference between the torus restriction and its leading part. -/
noncomputable def Dn (ζ e : DS) (ρ : ℝ) (n : ℕ) (b : ℝ) : PowerSeries ℂ :=
  Xb ζ ρ b ^ (2 * n) * Eb e ρ b - PowerSeries.C (((Real.cos b : ℝ) : ℂ) ^ (2 * n))

theorem cont_D (ζ e : DS) (ρ : ℝ) (n N : ℕ) : Continuous fun b => PowerSeries.coeff N (Dn ζ e ρ n b) := by
  simp only [Dn, map_sub]
  refine (cont_mul _ _ (cont_pow _ (cont_X ζ ρ) _) (cont_E e ρ) N).sub ?_
  simp only [PowerSeries.coeff_C]
  split_ifs <;> fun_prop

theorem Tor_G (h : Adapted ζ e ρ ε) (n : ℕ) (b : ℝ) :
    Tor ρ b (ζ ^ (2 * n) * e) =
      PowerSeries.X ^ (2 * n) * (PowerSeries.C ((ρ : ℂ) ^ (2 * n)) * (Xb ζ ρ b ^ (2 * n) * Eb e ρ b)) := by
  have a := Tor_z h b
  have c := Tor_e h b
  unfold Tor at a c ⊢
  rw [Phi_mul, Phi_pow, a, c, map_pow]; ring

theorem P_lower (h : Adapted ζ e ρ ε) (j n : ℕ) (hj : j < n) : P ζ e j n = 0 := by
  have := average_Tor ρ (ζ ^ (2 * n) * e) j
  simp only [Tor_G h] at this
  have z : ∀ b : ℝ, PowerSeries.coeff (2 * j) (PowerSeries.X ^ (2 * n) *
      (PowerSeries.C ((ρ : ℂ) ^ (2 * n)) * (Xb ζ ρ b ^ (2 * n) * Eb e ρ b))) = 0 := fun b => by
    rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  simp only [z, intervalIntegral.integral_zero] at this
  have hρ : (ρ : ℂ) ≠ 0 := by exact_mod_cast h.rho_pos.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  simpa [hρ, hp, P] using this.symm

theorem P_formula (h : Adapted ζ e ρ ε) (n k : ℕ) :
    (Real.pi : ℂ) * ((ρ : ℂ) ^ (2 * k) * P ζ e (n + k) n - if k = 0 then (p n : ℂ) else 0) =
      ∫ b in (-(Real.pi / 2))..(Real.pi / 2), PowerSeries.coeff (2 * k) (Dn ζ e ρ n b) := by
  have hρ : (ρ : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast h.rho_pos.ne')
  have a := average_Tor ρ (ζ ^ (2 * n) * e) (n + k)
  simp only [Tor_G h, show 2 * (n + k) = 2 * k + 2 * n by ring, PowerSeries.coeff_X_pow_mul,
    PowerSeries.coeff_C_mul] at a
  rw [intervalIntegral.integral_const_mul] at a
  have a' : ∫ b in (-(Real.pi / 2))..(Real.pi / 2), PowerSeries.coeff (2 * k) (Xb ζ ρ b ^ (2 * n) * Eb e ρ b) =
      Real.pi * ((ρ : ℂ) ^ (2 * k) * P ζ e (n + k) n) := by
    apply mul_left_cancel₀ hρ; rw [a, pow_add]; unfold P; ring
  simp only [Dn, map_sub]
  rw [intervalIntegral.integral_sub
    ((cont_mul _ _ (cont_pow _ (cont_X ζ ρ) _) (cont_E e ρ) _).intervalIntegrable _ _)
    (by simp only [PowerSeries.coeff_C]; split_ifs <;> exact (by fun_prop : Continuous _).intervalIntegrable _ _), a']
  have c : ∫ b in (-(Real.pi / 2))..(Real.pi / 2),
      PowerSeries.coeff (2 * k) (PowerSeries.C (((Real.cos b : ℝ) : ℂ) ^ (2 * n))) =
      if k = 0 then (Real.pi : ℂ) * p n else 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [mul_zero, PowerSeries.coeff_zero_C, if_true]
      have := integral_cos n
      have h2 := congrArg (fun x : ℝ => (x : ℂ)) this
      simp only [← intervalIntegral.integral_ofReal] at h2
      push_cast at h2 ⊢; exact h2
    · have : ∀ b : ℝ, PowerSeries.coeff (2 * k) (PowerSeries.C (((Real.cos b : ℝ) : ℂ) ^ (2 * n))) = 0 :=
        fun b => by rw [PowerSeries.coeff_C, if_neg (by omega)]
      simp only [this, intervalIntegral.integral_zero, if_neg hk.ne']
  rw [c]; split_ifs <;> ring

theorem W_two (k : ℕ) : W (2 * k) = ENNReal.ofReal √(1 + 4 * (k : ℝ)) := by
  unfold W; congr 2; push_cast; ring

theorem arc_const (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∫ b in (-(Real.pi / 2))..(Real.pi / 2), 24 * ε * Real.exp (-((n : ℝ) * Real.sin b ^ 2 / 8)) ≤
      Real.pi * (200 * ε * p n) := by
  rw [intervalIntegral.integral_const_mul]
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [p]; nlinarith [mul_nonneg hε hπ.le]
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have g := gauss_arc n (by linarith)
    have q := p_lower n
    have q0 := p_pos n
    have k : √(Real.pi / (n / (2 * Real.pi ^ 2))) ≤ Real.pi * (200 / 24) * p n := by
      apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have q2 : 1 ≤ (1 + 4 * (n : ℝ)) * p n ^ 2 := by
        have := pow_le_pow_left₀ zero_le_one q 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at this; linarith
      have q3 : 1 ≤ 5 * n * p n ^ 2 := q2.trans (by gcongr; linarith)
      rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)]
      have : Real.pi * (2 * Real.pi ^ 2) ≤ 8 * Real.pi ^ 2 := by nlinarith [sq_nonneg Real.pi]
      nlinarith [mul_le_mul_of_nonneg_left q3 (sq_nonneg Real.pi)]
    have := mul_le_mul_of_nonneg_left (g.trans k) (by positivity : 0 ≤ 24 * ε)
    refine this.trans (le_of_eq ?_); ring

/-- **Lemma 1, column form.** The n-th column of A - 𝒟, in the ℓ¹ norm of radius ρ with the
extra weight √(1+4k), is at most 200 ε p_n, uniformly in n. -/
theorem columns (h : Adapted ζ e ρ ε) (hε : ε ≤ 1 / 4) (n : ℕ) :
    ∑' k : ℕ, ENNReal.ofReal √(1 + 4 * (k : ℝ)) *
      ‖(ρ : ℂ) ^ (2 * k) * P ζ e (n + k) n - (if k = 0 then (p n : ℂ) else 0)‖ₑ ≤
      ENNReal.ofReal (200 * ε * p n) := by
  set I := Set.Ioc (-(Real.pi / 2)) (Real.pi / 2)
  have le : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hπ : ENNReal.ofReal Real.pi ≠ 0 := by simpa using Real.pi_pos
  have e0 := h.eps_nonneg
  rw [← ENNReal.mul_le_mul_iff_right hπ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul Real.pi_pos.le,
    ← ENNReal.tsum_mul_left]
  calc _ ≤ ∑' k : ℕ, ∫⁻ b in I, W (2 * k) * ‖PowerSeries.coeff (2 * k) (Dn ζ e ρ n b)‖ₑ := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        have hp : ENNReal.ofReal Real.pi = ‖(Real.pi : ℂ)‖ₑ := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        rw [lintegral_const_mul _ (cont_D ζ e ρ n _).enorm.measurable, W_two, mul_left_comm, hp, ← enorm_mul,
          P_formula h, intervalIntegral.integral_of_le le]
        gcongr; exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ b in I, ∑' k : ℕ, W (2 * k) * ‖PowerSeries.coeff (2 * k) (Dn ζ e ρ n b)‖ₑ :=
        (lintegral_tsum fun k => ((cont_D ζ e ρ n _).enorm.measurable.const_mul _).aemeasurable).symm
    _ ≤ ∫⁻ b in I, ENNReal.ofReal (24 * ε * Real.exp (-((n : ℝ) * Real.sin b ^ 2 / 8))) := by
        refine lintegral_mono fun b => ?_
        refine le_trans ?_ (point_bound h hε n b)
        exact ENNReal.tsum_comp_le_tsum_of_injective
          (mul_right_injective₀ (two_ne_zero (α := ℕ))) (fun N => W N * ‖PowerSeries.coeff N (Dn ζ e ρ n b)‖ₑ)
    _ = ENNReal.ofReal (∫ b in I, 24 * ε * Real.exp (-((n : ℝ) * Real.sin b ^ 2 / 8))) := by
        refine (ofReal_integral_eq_lintegral_ofReal ?_ (Filter.Eventually.of_forall fun b => by positivity)).symm
        exact ((by fun_prop : Continuous fun b : ℝ => 24 * ε * Real.exp (-((n : ℝ) * Real.sin b ^ 2 / 8))).integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [← intervalIntegral.integral_of_le le]; exact arc_const n ε e0

end Treschev
