import Treschev.N.Major
import Treschev.N.Weight
import Treschev.N.Resonance
/-! # n dimensions: weighted norms of series and their inverses -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {α : Type*}

/-- a submultiplicative weight on exponents -/
structure IsW (P : (α →₀ ℕ) → ℝ≥0∞) : Prop where
  zero : P 0 = 1
  add : ∀ a b, P (a + b) ≤ P a * P b
  fin : ∀ a, P a ≠ ⊤

/-- Σ |F_p| P(p) -/
noncomputable def nc (P : (α →₀ ℕ) → ℝ≥0∞) (F : MvPowerSeries α ℂ) : ℝ≥0∞ := ∑' p, ‖coeff p F‖ₑ * P p

variable {P : (α →₀ ℕ) → ℝ≥0∞}
theorem nc_coeff (F : MvPowerSeries α ℂ) (p) : ‖coeff p F‖ₑ * P p ≤ nc P F :=
  ENNReal.le_tsum (f := fun p => ‖coeff p F‖ₑ * P p) p
theorem nc_le {F : MvPowerSeries α ℂ} {H : MvPowerSeries α ℂ} (h : ∀ p, ‖coeff p F‖ₑ ≤ ‖coeff p H‖ₑ) : nc P F ≤ nc P H :=
  ENNReal.tsum_le_tsum fun p => mul_le_mul' (h p) le_rfl
theorem nc_zero : nc P (0 : MvPowerSeries α ℂ) = 0 := by simp [nc]
theorem nc_add (F H : MvPowerSeries α ℂ) : nc P (F + H) ≤ nc P F + nc P H := by
  rw [nc, nc, nc, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [map_add, ← add_mul]; exact mul_le_mul' (eNorm_add_le _ _) le_rfl
theorem nc_neg (F : MvPowerSeries α ℂ) : nc P (-F) = nc P F := by simp [nc]
theorem nc_sub (F H : MvPowerSeries α ℂ) : nc P (F - H) ≤ nc P F + nc P H := by
  rw [sub_eq_add_neg, ← nc_neg H]; exact nc_add _ _
theorem nc_sum {β : Type*} (s : Finset β) (F : β → MvPowerSeries α ℂ) : nc P (∑ i ∈ s, F i) ≤ ∑ i ∈ s, nc P (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nc_zero]
  | insert a s h ih => rw [sum_insert h, sum_insert h]; exact (nc_add _ _).trans (add_le_add le_rfl ih)
theorem nc_C (h : IsW P) (c : ℂ) : nc P (C c : MvPowerSeries α ℂ) = ‖c‖ₑ := by
  classical
  rw [nc, tsum_eq_single 0 fun p hp => by rw [coeff_C, ite_eq_right hp]; simp]
  rw [coeff_C, ite_eq_left rfl, h.zero, mul_one]
theorem nc_one (h : IsW P) : nc P (1 : MvPowerSeries α ℂ) = 1 := by
  rw [← map_one (C (σ := α) (R := ℂ)), nc_C h]; simp

theorem nc_mul (h : IsW P) (F H : MvPowerSeries α ℂ) : nc P (F * H) ≤ nc P F * nc P H := by
  classical
  calc nc P (F * H) ≤ ∑' K, ∑ p ∈ antidiagonal K, (‖coeff p.1 F‖ₑ * P p.1) * (‖coeff p.2 H‖ₑ * P p.2) := by
        refine ENNReal.tsum_le_tsum fun K => ?_
        rw [coeff_mul]
        refine (mul_le_mul' (eNorm_sum_le _ _) le_rfl).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun p hp => ?_
        rw [← HasAntidiagonal.mem_antidiagonal.mp hp]
        calc _ ≤ (‖coeff p.1 F‖ₑ * ‖coeff p.2 H‖ₑ) * (P p.1 * P p.2) := mul_le_mul' (eNorm_mul _ _).le (h.add _ _)
          _ = _ := by ring
    _ = _ := by
        rw [tsum_antidiagonal (fun p => (‖coeff p.1 F‖ₑ * P p.1) * (‖coeff p.2 H‖ₑ * P p.2)), ENNReal.tsum_prod']
        simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]; rfl
theorem nc_pow (h : IsW P) (F : MvPowerSeries α ℂ) (n : ℕ) : nc P (F ^ n) ≤ nc P F ^ n := by
  induction n with
  | zero => simp [nc_one h]
  | succ n ih => rw [pow_succ, pow_succ]; exact (nc_mul h _ _).trans (mul_le_mul' ih le_rfl)

/-- coefficientwise absolute value -/
noncomputable def ab (F : MvPowerSeries α ℂ) : MvPowerSeries α ℝ≥0∞ := fun p => ‖coeff p F‖ₑ
theorem ab_pow (F : MvPowerSeries α ℂ) (n : ℕ) (p) : ‖coeff p (F ^ n)‖ₑ ≤ coeff p (ab F ^ n) := by
  classical
  induction n generalizing p with
  | zero => rw [pow_zero, pow_zero, coeff_one, coeff_one]; split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    exact (eNorm_sum_le _ _).trans (sum_le_sum fun q _ => (eNorm_mul _ _).le.trans (mul_le_mul' (ih _) le_rfl))

/-- **Neumann series**: a series close to a nonzero constant has an inverse, with a bound. -/
theorem exists_inv (h : IsW P) (F : MvPowerSeries α ℂ) (c : ℂ) (hc : c ≠ 0) (hF : nc P (F - C c) ≤ ‖c‖ₑ / 2) :
    ∃ H : MvPowerSeries α ℂ, F * H = 1 ∧ nc P H ≤ 2 * ‖c‖ₑ⁻¹ := by
  classical
  have c0 : ‖c‖ₑ ≠ 0 := by simpa using hc
  have ct : ‖c‖ₑ ≠ ⊤ := enorm_ne_top
  have k0 : coeff 0 F ≠ 0 := fun h0 => by
    have := (nc_coeff (P := P) (F - C c) 0).trans hF
    rw [map_sub, h0, zero_sub, coeff_zero_C, eNorm_neg, h.zero, mul_one] at this
    exact absurd this (not_le.mpr (ENNReal.half_lt_self c0 ct))
  set H := F⁻¹
  have fh : F * H = 1 := MvPowerSeries.mul_inv_cancel F (by simpa using k0)
  refine ⟨H, fh, ?_⟩
  -- H = c⁻¹ - c⁻¹ (F - c) H, iterate on finite boxes
  set D := F - C c
  have eq : C c * H = 1 - D * H := by rw [← fh]; simp only [D]; ring
  have key : ∀ T : α →₀ ℕ, ∑ p ∈ Finset.Iic T, ‖coeff p H‖ₑ * P p ≤ 2 * ‖c‖ₑ⁻¹ := fun T => by
    have ht : ∑ p ∈ Finset.Iic T, ‖coeff p H‖ₑ * P p ≠ ⊤ := ENNReal.sum_ne_top.mpr fun p _ => ENNReal.mul_ne_top enorm_ne_top (h.fin p)
    set A := ∑ p ∈ Finset.Iic T, ‖coeff p H‖ₑ * P p
    have b : ‖c‖ₑ * A ≤ 1 + ‖c‖ₑ / 2 * A := by
      let H' : MvPowerSeries α ℂ := fun p => if p ≤ T then coeff p H else 0
      have cH : ∀ p, coeff p H' = if p ≤ T then coeff p H else 0 := fun p => rfl
      have nH : nc P H' = A := by
        rw [nc, tsum_eq_sum (s := Finset.Iic T) fun p hp => by rw [cH, ite_eq_right (by simpa using hp)]; simp]
        exact sum_congr rfl fun p hp => by rw [cH, ite_eq_left (Finset.mem_Iic.mp hp)]
      calc _ = ∑ p ∈ Finset.Iic T, ‖coeff p (1 - D * H')‖ₑ * P p := by
            rw [mul_sum]
            refine sum_congr rfl fun p hp => ?_
            have hp := Finset.mem_Iic.mp hp
            have : coeff p (D * H') = coeff p (D * H) := by
              rw [coeff_mul, coeff_mul]
              refine sum_congr rfl fun q hq => ?_
              have : q.2 ≤ T := le_trans (by rw [← HasAntidiagonal.mem_antidiagonal.mp hq]; exact le_add_self) hp
              rw [cH, ite_eq_left this]
            rw [map_sub, this, ← map_sub, ← eq, coeff_C_mul, eNorm_mul, mul_assoc]
        _ ≤ nc P (1 - D * H') := ENNReal.sum_le_tsum _
        _ ≤ nc P 1 + nc P D * nc P H' := (nc_sub _ _).trans (add_le_add le_rfl (nc_mul h _ _))
        _ ≤ _ := by rw [nc_one h, nH]; gcongr
    have fin : ‖c‖ₑ / 2 * A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.div_ne_top ct two_ne_zero) ht
    have : ‖c‖ₑ / 2 * A ≤ 1 := by
      have e : ‖c‖ₑ * A = ‖c‖ₑ / 2 * A + ‖c‖ₑ / 2 * A := by rw [← add_mul, ENNReal.add_halves]
      rw [e] at b; exact (ENNReal.add_le_add_iff_right fin).mp b
    calc A = 2 * ‖c‖ₑ⁻¹ * (‖c‖ₑ / 2 * A) := by
          rw [div_eq_mul_inv]
          calc A = (‖c‖ₑ * ‖c‖ₑ⁻¹) * (2 * 2⁻¹) * A := by
                rw [ENNReal.mul_inv_cancel c0 ct, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, one_mul]
            _ = _ := by ring
      _ ≤ 2 * ‖c‖ₑ⁻¹ * 1 := by gcongr
      _ = _ := mul_one _
  rw [nc, tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  exact (sum_le_sum_of_subset fun p hp => Finset.mem_Iic.mpr (Finset.le_sup (f := id) hp)).trans (key (S.sup id))

section ball
variable {ι : Type*} [Fintype ι]
/-- the ball weight sup{r^N : Σ r_l² ≤ ρ²} = ρ^|N| Π (N_l/|N|)^(N_l/2) -/
noncomputable def W (ρ : ℝ) (N : ι →₀ ℕ) : ℝ := ρ ^ deg N * √(w N)
theorem W_nonneg {ρ : ℝ} (h : 0 ≤ ρ) (N : ι →₀ ℕ) : 0 ≤ W ρ N := by unfold W; positivity
theorem w_submul (a b : ι →₀ ℕ) : w (a + b) ≤ w a * w b := by
  rw [w_add]
  exact mul_le_mul (qp_le_w a _ (dir_nonneg _) (dir_sum _)) (qp_le_w b _ (dir_nonneg _) (dir_sum _)) (qp_nonneg (dir_nonneg _) _) (w_pos a).le
theorem W_add {ρ : ℝ} (h : 0 ≤ ρ) (a b : ι →₀ ℕ) : W ρ (a + b) ≤ W ρ a * W ρ b := by
  unfold W; rw [deg_add, pow_add]
  calc _ ≤ ρ ^ deg a * ρ ^ deg b * (√(w a) * √(w b)) := by
        rw [← Real.sqrt_mul (w_pos a).le]; gcongr; exact w_submul a b
    _ = _ := by ring
theorem W_zero (ρ : ℝ) : W ρ (0 : ι →₀ ℕ) = 1 := by simp [W, w, qp]
/-- a point of the closed ball: r^N ≤ W -/
theorem prod_le_W {ρ : ℝ} (h : 0 < ρ) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i ^ 2 ≤ ρ ^ 2) (N : ι →₀ ℕ) :
    ∏ i, r i ^ N i ≤ W ρ N := by
  have q := qp_le_w N (fun i => (r i / ρ) ^ 2) (fun _ => sq_nonneg _) (by
    simp only [div_pow]; rw [← sum_div]; exact div_le_one_of_le₀ hs (sq_nonneg _))
  have e : qp (fun i => (r i / ρ) ^ 2) N = (∏ i, (r i / ρ) ^ N i) ^ 2 := by
    rw [qp, ← prod_pow]; exact prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]
  have n0 : 0 ≤ ∏ i, (r i / ρ) ^ N i := prod_nonneg fun i _ => pow_nonneg (div_nonneg (hr i) h.le) _
  have b : ∏ i, (r i / ρ) ^ N i ≤ √(w N) := Real.le_sqrt_of_sq_le (e ▸ q)
  calc _ = ρ ^ deg N * ∏ i, (r i / ρ) ^ N i := by
        rw [deg, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
        exact prod_congr rfl fun i _ => by rw [← mul_pow, mul_div_cancel₀ _ h.ne']
    _ ≤ _ := by unfold W; gcongr
/-- the weight of c^t is the weight of z^t w^t -/
theorem ball_eq (ρ : ℝ) (t : ι →₀ ℕ) : W ρ (t + t) = w t * ρ ^ (2 * deg t) := by
  have : w (t + t) = w t ^ 2 := by
    have d : dir (t + t) = dir t := by
      funext i; simp only [dir, deg_add, add_apply]; push_cast
      rw [← two_mul, ← two_mul, mul_div_mul_left _ _ two_ne_zero]
    rw [w, d, qp_add, sq]; rfl
  rw [W, this, Real.sqrt_sq (w_pos t).le, deg_add, ← two_mul, mul_comm]

/-- weight of z^j w^k on the ball, |z| = |w| -/
noncomputable def Wb (ρ : ℝ) (x : ι ⊕ ι →₀ ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (W ρ ((Finsupp.sumFinsuppAddEquivProdFinsupp x).1 + (Finsupp.sumFinsuppAddEquivProdFinsupp x).2))
theorem isW_ball {ρ : ℝ} (h : 0 ≤ ρ) : IsW (Wb (ι := ι) ρ) where
  zero := by simp [Wb, W_zero]
  add a b := by
    unfold Wb; rw [← ENNReal.ofReal_mul (W_nonneg h _), map_add, Prod.fst_add, Prod.snd_add, add_add_add_comm]
    exact ENNReal.ofReal_le_ofReal (W_add h _ _)
  fin _ := ENNReal.ofReal_ne_top
theorem isW_one {ρ : ℝ} (h : 0 ≤ ρ) : IsW (fun N : ι →₀ ℕ => ENNReal.ofReal (W ρ N)) where
  zero := by simp [W_zero]
  add a b := by rw [← ENNReal.ofReal_mul (W_nonneg h _)]; exact ENNReal.ofReal_le_ofReal (W_add h _ _)
  fin _ := ENNReal.ofReal_ne_top
end ball
end Treschev.N
#print axioms Treschev.N.exists_inv
#print axioms Treschev.N.ball_eq
#print axioms Treschev.N.isW_ball
