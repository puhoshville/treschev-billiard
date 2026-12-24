import Treschev.Tori
import Treschev.Arc
import Treschev.Triangular
set_option linter.deprecated false

/-! Inversion of the averaging operator without loss of domain. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

open MeasureTheory

theorem p_diff (n : ℕ) : p n - p (n + 1) = p n / (2 * n + 2) := by
  have := p_succ n
  rw [eq_div_iff (by positivity)]; linarith
theorem p_mul_le (n k : ℕ) : p n * p k ≤ p (n + k) := by
  induction k with
  | zero => simp [p]
  | succ k ih =>
    have a := p_succ k
    have b := p_succ (n + k)
    have q := mul_pos (p_pos n) (p_pos k)
    push_cast at b
    have e1 : p (k + 1) = (2 * k + 1) / (2 * k + 2) * p k := by field_simp; linarith
    have e2 : p (n + k + 1) = (2 * (n + k) + 1) / (2 * (n + k) + 2) * p (n + k) := by field_simp; linarith
    have c : (2 * (k : ℝ) + 1) / (2 * k + 2) ≤ (2 * (n + k) + 1) / (2 * (n + k) + 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [← add_assoc, e1, e2, mul_left_comm]
    exact mul_le_mul c ih q.le (by positivity)
theorem p_ge (k : ℕ) : 1 / (2 * (k : ℝ) + 1) ≤ p k := by
  induction k with
  | zero => simp [p]
  | succ k ih =>
    have a := p_succ k
    rw [div_le_iff₀ (by positivity)] at ih ⊢
    push_cast
    nlinarith [p_pos (k + 1), mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (p_pos (k + 1)).le]

/-- Matrix of the averaging operator: coefficient of (zw)^j in m^{2n}·e. -/
noncomputable def P (m e : DS) (j n : ℕ) : ℂ := cf (m ^ (2 * n) * e) (j, j)
/-- The average of the torus restriction is the diagonal coefficient. -/
theorem average_Tor (r : ℝ) (F : DS) (j : ℕ) :
    ∫ b in (-(Real.pi / 2))..(Real.pi / 2), PowerSeries.coeff (2 * j) (Tor r b F) =
      Real.pi * ((r : ℂ) ^ (2 * j) * cf F (j, j)) := by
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
theorem cont_X (m : DS) (r : ℝ) (N : ℕ) : Continuous fun b => PowerSeries.coeff N (Xb m r b) := by
  simp only [Xb, coeff_mk, cs]; fun_prop
theorem cont_E (e : DS) (r : ℝ) (N : ℕ) : Continuous fun b => PowerSeries.coeff N (Eb e r b) := by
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
noncomputable def Dn (m e : DS) (r : ℝ) (n : ℕ) (b : ℝ) : PowerSeries ℂ :=
  Xb m r b ^ (2 * n) * Eb e r b - PowerSeries.C (((Real.cos b : ℝ) : ℂ) ^ (2 * n))
theorem cont_D (m e : DS) (r : ℝ) (n N : ℕ) : Continuous fun b => PowerSeries.coeff N (Dn m e r n b) := by
  simp only [Dn, map_sub]
  refine (cont_mul _ _ (cont_pow _ (cont_X m r) _) (cont_E e r) N).sub ?_
  simp only [PowerSeries.coeff_C]
  split_ifs <;> fun_prop

variable {m e : DS} {r β : ℝ}

theorem Tor_G (h : Adapted m e r β) (n : ℕ) (b : ℝ) :
    Tor r b (m ^ (2 * n) * e) =
      PowerSeries.X ^ (2 * n) * (PowerSeries.C ((r : ℂ) ^ (2 * n)) * (Xb m r b ^ (2 * n) * Eb e r b)) := by
  have a := Tor_z h b
  have c := Tor_e h b
  unfold Tor at a c ⊢
  rw [Phi_mul, Phi_pow, a, c, map_pow]; ring
theorem P_lower (h : Adapted m e r β) (j n : ℕ) (hj : j < n) : P m e j n = 0 := by
  have := average_Tor r (m ^ (2 * n) * e) j
  simp only [Tor_G h] at this
  have z : ∀ b : ℝ, PowerSeries.coeff (2 * j) (PowerSeries.X ^ (2 * n) *
      (PowerSeries.C ((r : ℂ) ^ (2 * n)) * (Xb m r b ^ (2 * n) * Eb e r b))) = 0 := fun b => by
    rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  simp only [z, intervalIntegral.integral_zero] at this
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast h.rpos.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  simpa [hr, hp, P] using this.symm
/-- The entries of the matrix as averages over tori. -/
theorem P_formula (h : Adapted m e r β) (n k : ℕ) :
    (Real.pi : ℂ) * ((r : ℂ) ^ (2 * k) * P m e (n + k) n - if k = 0 then (p n : ℂ) else 0) =
      ∫ b in (-(Real.pi / 2))..(Real.pi / 2), PowerSeries.coeff (2 * k) (Dn m e r n b) := by
  have hr : (r : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast h.rpos.ne')
  have a := average_Tor r (m ^ (2 * n) * e) (n + k)
  simp only [Tor_G h, show 2 * (n + k) = 2 * k + 2 * n by ring, PowerSeries.coeff_X_pow_mul,
    PowerSeries.coeff_C_mul] at a
  rw [intervalIntegral.integral_const_mul] at a
  have a' : ∫ b in (-(Real.pi / 2))..(Real.pi / 2), PowerSeries.coeff (2 * k) (Xb m r b ^ (2 * n) * Eb e r b) =
      Real.pi * ((r : ℂ) ^ (2 * k) * P m e (n + k) n) := by
    apply mul_left_cancel₀ hr; rw [a, pow_add]; unfold P; ring
  simp only [Dn, map_sub]
  rw [intervalIntegral.integral_sub
    ((cont_mul _ _ (cont_pow _ (cont_X m r) _) (cont_E e r) _).intervalIntegrable _ _)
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
/-- The perturbation is small where cos b/2 is close to 1. -/
theorem D_bound (h : Adapted m e r β) (n : ℕ) {b : ℝ} (hb : |b| ≤ Real.pi / 2) :
    nrm (Dn m e r n b) ≤
      ENNReal.ofReal (2 * β * (2 * n + 1) * (Real.sin (b / 2) ^ 2 * Real.cos (b / 2) ^ (2 * n))) := by
  have e0 := h.b0
  have hb' := abs_le.mp hb
  have x0 : 0 ≤ Real.cos (b / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have x1 : Real.cos (b / 2) ≤ 1 := Real.cos_le_one _
  have cb : Real.cos b = 2 * Real.cos (b / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
  have c0 : 0 ≤ Real.cos b := Real.cos_nonneg_of_mem_Icc hb'
  have sb : β / 2 * Real.sin b ^ 2 = 2 * β * (Real.sin (b / 2) ^ 2 * Real.cos (b / 2) ^ 2) := by
    rw [show Real.sin b = 2 * Real.sin (b / 2) * Real.cos (b / 2) by rw [← Real.sin_two_mul]; congr 1; ring]; ring
  have hx := X_close h b
  have he := E_close h b
  have nx := X_half h hb
  rw [sb] at hx he
  set x := Real.cos (b / 2)
  set s := Real.sin (b / 2) ^ 2 with hs
  have s0 : 0 ≤ s := sq_nonneg _
  rcases n with _ | n
  · simp only [Dn, mul_zero, pow_zero, one_mul, map_one]
    refine he.trans (ENNReal.ofReal_le_ofReal ?_)
    have := mul_le_mul_of_nonneg_left (pow_le_one₀ x0 x1 : x ^ 2 ≤ 1) (by positivity : 0 ≤ 2 * β * s)
    push_cast; linarith
  · set c := PowerSeries.C ((Real.cos b : ℝ) : ℂ) with hc
    have nc : nrm c ≤ ENNReal.ofReal x := by
      rw [hc, nrm_C, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg c0]
      apply ENNReal.ofReal_le_ofReal; nlinarith
    have split : Dn m e r (n + 1) b =
        (Xb m r b ^ (2 * n + 1 + 1) - c ^ (2 * n + 1 + 1)) + Xb m r b ^ (2 * n + 1 + 1) * (Eb e r b - 1) := by
      rw [Dn, map_pow, ← hc, show 2 * (n + 1) = 2 * n + 1 + 1 by ring]; ring
    rw [split]
    refine (nrm_add _ _).trans ?_
    have b1 := nrm_pow_sub _ _ _ _ nx nc hx (2 * n + 1)
    have b2 := (nrm_mul (Xb m r b ^ (2 * n + 1 + 1)) (Eb e r b - 1)).trans
      (mul_le_mul' (nrm_pow_le _ _ nx (2 * n + 1 + 1)) he)
    refine (add_le_add b1 b2).trans ?_
    have cast : ((2 * n + 1 : ℕ) : ℝ≥0∞) + 1 = ENNReal.ofReal ((2 * n + 1 + 1 : ℕ) : ℝ) := by
      rw [ENNReal.ofReal_natCast]; push_cast; ring
    rw [cast, ← ENNReal.ofReal_pow x0, ← ENNReal.ofReal_pow x0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have y : (2 * (n : ℝ) + 2) * x + x ^ 2 ≤ 2 * n + 3 := by
      nlinarith [mul_le_mul_of_nonneg_left x1 (by positivity : 0 ≤ 2 * (n : ℝ) + 2)]
    have := mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ 2 * β * s * x ^ (2 * n + 2))
    push_cast
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring
theorem arc_mean (n : ℕ) :
    ∫ b in (-(Real.pi / 2))..(Real.pi / 2), Real.sin (b / 2) ^ 2 * Real.cos (b / 2) ^ (2 * n) ≤
      2 * Real.pi * (p n / (2 * n + 2)) := by
  have hπ := Real.pi_pos
  have c : Continuous fun b : ℝ => Real.sin b ^ 2 * Real.cos b ^ (2 * n) := by fun_prop
  have e := intervalIntegral.integral_comp_div (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (fun b => Real.sin b ^ 2 * Real.cos b ^ (2 * n)) (two_ne_zero (α := ℝ))
  rw [e, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ two_pos.le
  have t : ∫ b in (-(Real.pi / 2))..(Real.pi / 2), Real.sin b ^ 2 * Real.cos b ^ (2 * n) =
      Real.pi * (p n / (2 * n + 2)) := by
    rw [← p_diff, mul_sub, ← integral_cos, ← integral_cos, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun b _ => ?_
    simp only [Real.sin_sq]; ring
  rw [← t]
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    (Filter.Eventually.of_forall fun b => mul_nonneg (sq_nonneg _) (by rw [pow_mul]; positivity))
    (c.intervalIntegrable _ _)
theorem W_two (k : ℕ) : ENNReal.ofReal (2 * (k : ℝ) + 1) ≤ W (2 * k) := by
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast; rw [add_comm]
  exact le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) three_ne_zero
/-- **Lemma 3.3, step 1.** The n-th column differs from the diagonal one by at most 4β p_n, uniformly in n. -/
theorem columns (h : Adapted m e r β) (n : ℕ) :
    ∑' k : ℕ, ENNReal.ofReal (2 * (k : ℝ) + 1) *
      ‖(r : ℂ) ^ (2 * k) * P m e (n + k) n - (if k = 0 then (p n : ℂ) else 0)‖ₑ ≤ ENNReal.ofReal (4 * β * p n) := by
  set I := Set.Ioc (-(Real.pi / 2)) (Real.pi / 2)
  have le : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hπ : ENNReal.ofReal Real.pi ≠ 0 := by simpa using Real.pi_pos
  have e0 := h.b0
  have cn : Continuous fun b : ℝ => 2 * β * (2 * n + 1) * (Real.sin (b / 2) ^ 2 * Real.cos (b / 2) ^ (2 * n)) := by
    fun_prop
  rw [← ENNReal.mul_le_mul_iff_right hπ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul Real.pi_pos.le,
    ← ENNReal.tsum_mul_left]
  calc _ ≤ ∑' k : ℕ, ∫⁻ b in I, W (2 * k) * ‖PowerSeries.coeff (2 * k) (Dn m e r n b)‖ₑ := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        have hp : ENNReal.ofReal Real.pi = ‖(Real.pi : ℂ)‖ₑ := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        rw [lintegral_const_mul _ (cont_D m e r n _).enorm.measurable, mul_left_comm, hp, ← enorm_mul,
          P_formula h, intervalIntegral.integral_of_le le]
        exact mul_le_mul' (W_two k) (enorm_integral_le_lintegral_enorm _)
    _ = ∫⁻ b in I, ∑' k : ℕ, W (2 * k) * ‖PowerSeries.coeff (2 * k) (Dn m e r n b)‖ₑ :=
        (lintegral_tsum fun k => ((cont_D m e r n _).enorm.measurable.const_mul _).aemeasurable).symm
    _ ≤ ∫⁻ b in I, ENNReal.ofReal (2 * β * (2 * n + 1) * (Real.sin (b / 2) ^ 2 * Real.cos (b / 2) ^ (2 * n))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun b hb => ?_
        refine le_trans ?_ (D_bound h n (abs_le.mpr ⟨hb.1.le, hb.2⟩))
        exact ENNReal.tsum_comp_le_tsum_of_injective
          (mul_right_injective₀ (two_ne_zero (α := ℕ))) (fun N => W N * ‖PowerSeries.coeff N (Dn m e r n b)‖ₑ)
    _ = ENNReal.ofReal (∫ b in I, 2 * β * (2 * n + 1) * (Real.sin (b / 2) ^ 2 * Real.cos (b / 2) ^ (2 * n))) := by
        refine (ofReal_integral_eq_lintegral_ofReal (cn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (Filter.Eventually.of_forall fun b => ?_)).symm
        have : 0 ≤ Real.cos (b / 2) ^ (2 * n) := by rw [pow_mul]; positivity
        positivity
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [← intervalIntegral.integral_of_le le, intervalIntegral.integral_const_mul]
        refine (mul_le_mul_of_nonneg_left (arc_mean n) (by positivity)).trans ?_
        have f : (2 * (n : ℝ) + 1) / (2 * n + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have := mul_le_mul_of_nonneg_left f (by have := p_pos n; positivity : 0 ≤ 4 * β * Real.pi * p n)
        refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring
theorem p_le_mul (n k : ℕ) : p n ≤ (2 * k + 1) * p (n + k) := by
  have a := p_ge k
  rw [div_le_iff₀ (by positivity)] at a
  nlinarith [mul_le_mul_of_nonneg_left a (p_pos n).le,
    mul_le_mul_of_nonneg_left (p_mul_le n k) (by positivity : 0 ≤ 2 * (k : ℝ) + 1)]
theorem column_half (h : Adapted m e r β) (n K : ℕ) :
    ∑ k ∈ range K, ‖(r : ℂ) ^ (2 * k) * P m e (n + k) n - (if k = 0 then (p n : ℂ) else 0)‖ / p (n + k) ≤ 1 / 2 := by
  have e0 := h.b0
  have pn := p_pos n
  set x : ℕ → ℂ := fun k => (r : ℂ) ^ (2 * k) * P m e (n + k) n - (if k = 0 then (p n : ℂ) else 0)
  have c := (ENNReal.sum_le_tsum (range K)).trans (columns h n)
  have c2 : ENNReal.ofReal (∑ k ∈ range K, (2 * (k : ℝ) + 1) * ‖x k‖) ≤ ENNReal.ofReal (4 * β * p n) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
    refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) c
    rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
  have c3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp c2
  have c4 : ∑ k ∈ range K, ‖x k‖ / p (n + k) ≤ (∑ k ∈ range K, (2 * (k : ℝ) + 1) * ‖x k‖) / p n := by
    rw [sum_div]
    refine sum_le_sum fun k _ => ?_
    rw [div_le_div_iff₀ (p_pos _) pn]
    nlinarith [mul_le_mul_of_nonneg_left (p_le_mul n k) (norm_nonneg (x k))]
  refine c4.trans ((div_le_iff₀ pn).mpr (c3.trans ?_))
  nlinarith [mul_le_mul_of_nonneg_right h.b8 pn.le]

theorem P_diag_ne (h : Adapted m e r β) (n : ℕ) : P m e n n ≠ 0 := by
  intro h0
  have := column_half h n 1
  simp [h0, abs_of_pos (p_pos n), (p_pos n).ne'] at this
  norm_num at this
/-- **Lemma 3.3.** The equation ⟨Σ a_n m^{2n} e⟩ = g has exactly one formal solution. -/
theorem average_inv (h : Adapted m e r β) (g : ℕ → ℂ) :
    ∃! a : ℕ → ℂ, ∀ j, ∑ n ∈ range (j + 1), P m e j n * a n = g j := by
  have s := solve_spec (P m e) (P_diag_ne h) g
  exact ⟨solve (P m e) g, s, fun a ha => solve_unique _ (P_diag_ne h) _ _ fun j => by rw [ha, s]⟩
/-- The bound, with the same radius on both sides. -/
theorem average_bound (h : Adapted m e r β) {a g : ℕ → ℂ} (ha : ∀ j, ∑ n ∈ range (j + 1), P m e j n * a n = g j) (J : ℕ) :
    ∑ n ∈ range J, ‖a n‖ * r ^ (2 * n) ≤ 2 * ∑ n ∈ range J, ‖g n‖ * r ^ (2 * n) / p n :=
  triangular_bound _ p p_pos r h.rpos (column_half h) a g ha J
theorem average_order (h : Adapted m e r β) {a g : ℕ → ℂ} (ha : ∀ j, ∑ n ∈ range (j + 1), P m e j n * a n = g j) {N : ℕ}
    (hg : ∀ j < N, g j = 0) : ∀ k < N, a k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have := ha k
    rw [sum_range_succ, sum_eq_zero fun n hn => by
      rw [ih n (mem_range.mp hn) ((mem_range.mp hn).trans hk), mul_zero], zero_add, hg k hk] at this
    exact (mul_eq_zero.mp this).resolve_left (P_diag_ne h k)

end Treschev
