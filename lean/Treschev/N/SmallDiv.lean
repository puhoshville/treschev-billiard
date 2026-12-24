import Treschev.N.Action
import Treschev.N.Resonance
import Treschev.N.LemmaTwo
/-! # n dimensions: small divisors with bounds -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the torus weight j-k of z^j w^k -/
noncomputable def wt : (ι ⊕ ι →₀ ℕ) →+ (ι → ℤ) where
  toFun p i := (p (Sum.inl i) : ℤ) - p (Sum.inr i)
  map_zero' := by ext; simp
  map_add' p q := by ext i; simp; ring
omit [Fintype ι] [DecidableEq ι] in
theorem wt_apply (p : ι ⊕ ι →₀ ℕ) (i) : wt p i = (p (Sum.inl i) : ℤ) - p (Sum.inr i) := rfl
/-- weight of the variable -/
def chi : ι ⊕ ι → ι → ℤ := Sum.elim (fun i => Pi.single i 1) fun i => -Pi.single i 1

/-- |s|₁ -/
def l1 (s : ι → ℤ) : ℕ := ∑ i, (s i).natAbs
omit [DecidableEq ι] in
theorem l1_add (s t : ι → ℤ) : l1 (s + t) ≤ l1 s + l1 t := by
  unfold l1; rw [← sum_add_distrib]; exact sum_le_sum fun i _ => Int.natAbs_add_le _ _
omit [DecidableEq ι] in
theorem l1_neg (s : ι → ℤ) : l1 (-s) = l1 s := by simp [l1]
theorem l1_chi (a : ι ⊕ ι) : l1 (chi a) = 1 := by
  have : ∀ i : ι, l1 (Pi.single i 1 : ι → ℤ) = 1 := fun i => by
    rw [l1, sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp
  rcases a with i | i
  · exact this i
  · exact (l1_neg _).trans (this i)
omit [DecidableEq ι] in
theorem l1_wt (p : ι ⊕ ι →₀ ℕ) : l1 (wt p) ≤ ∑ i, p i := by
  rw [l1, Fintype.sum_sum_type, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [wt_apply]; omega

/-- λ^s -/
noncomputable def pw (lam : ι → ℂ) (s : ι → ℤ) : ℂ := ∏ i, lam i ^ s i
/-- **Diophantine condition**, with a natural exponent -/
def Dio (lam : ι → ℂ) (g : ℝ) (T : ℕ) : Prop := ∀ s : ι → ℤ, s ≠ 0 → 1 ≤ g * (l1 s : ℝ) ^ T * ‖pw lam s - 1‖

section
variable {lam : ι → ℂ} (hl : ∀ i, lam i ≠ 0)
include hl
omit [DecidableEq ι] in
theorem pw_add (s t : ι → ℤ) : pw lam (s + t) = pw lam s * pw lam t := by
  unfold pw; rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ => zpow_add₀ (hl i) _ _
omit hl [DecidableEq ι] in
theorem pw_zero : pw lam 0 = 1 := by simp [pw]
omit [DecidableEq ι] in
theorem pw_ne (s) : pw lam s ≠ 0 := prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hl i)
omit [DecidableEq ι] in
theorem pw_neg (s) : pw lam (-s) = (pw lam s)⁻¹ := by
  have := pw_add hl (-s) s
  rw [neg_add_cancel, pw_zero] at this; exact eq_inv_of_mul_eq_one_left this.symm
theorem pw_chi (a : ι ⊕ ι) : pw lam (chi a) = lamv lam a := by
  have : ∀ i : ι, pw lam (Pi.single i 1) = lam i := fun i => by
    rw [pw, prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp
  rcases a with i | i
  · exact this i
  · change pw lam (-Pi.single i 1) = _
    rw [pw_neg hl, this]; rfl
omit [DecidableEq ι] in
theorem coeff_rot (F : Ser (ι ⊕ ι)) (p) : coeff p (rot hl F) = pw lam (wt p) * coeff p F := by
  rw [rot_apply, coeff_rescale]; congr 1
  rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type, pw, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [wt_apply, zpow_sub₀ (hl i), zpow_natCast, zpow_natCast]; simp [lamv, div_eq_mul_inv]
omit [DecidableEq ι] in
theorem coeff_rot_symm (F : Ser (ι ⊕ ι)) (p) : coeff p ((rot hl).symm F) = (pw lam (wt p))⁻¹ * coeff p F := by
  have := coeff_rot hl ((rot hl).symm F) p
  rw [RingEquiv.apply_symm_apply] at this
  rw [this, ← mul_assoc, inv_mul_cancel₀ (pw_ne hl _), one_mul]
/-- s ↦ λ^{-s} as a character -/
noncomputable def nuc : AddChar (ι → ℤ) ℂ where
  toFun s := (pw lam s)⁻¹
  map_zero_eq_one' := by rw [pw_zero, inv_one]
  map_add_eq_mul' s t := by rw [pw_add hl, mul_inv]
end

omit [DecidableEq ι] in
theorem pw_norm {lam : ι → ℂ} (h : ∀ i, ‖lam i‖ = 1) (s) : ‖pw lam s‖ = 1 := by
  rw [pw, norm_prod]; exact prod_eq_one fun i _ => by rw [norm_zpow, h, one_zpow]
omit [DecidableEq ι] in
/-- rotations preserve every weighted norm -/
theorem nc_rot {lam : ι → ℂ} (h : ∀ i, ‖lam i‖ = 1) (hl : ∀ i, lam i ≠ 0) (P : (ι ⊕ ι →₀ ℕ) → ℝ≥0∞) (F) : nc P (rot hl F) = nc P F :=
  tsum_congr fun p => by rw [coeff_rot, enorm_mul, ← ofReal_norm (pw lam _), pw_norm h, ENNReal.ofReal_one, one_mul]
omit [DecidableEq ι] in
theorem nc_rot_symm {lam : ι → ℂ} (h : ∀ i, ‖lam i‖ = 1) (hl : ∀ i, lam i ≠ 0) (P : (ι ⊕ ι →₀ ℕ) → ℝ≥0∞) (F) : nc P ((rot hl).symm F) = nc P F := by
  rw [← nc_rot h hl, RingEquiv.apply_symm_apply]

/-- (k+2) θ^k ≤ 2/(1-θ) -/
theorem lin_geo {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ < 1) (k : ℕ) : ((k : ℝ) + 2) * θ ^ k ≤ 2 / (1 - θ) := by
  have a : ((k : ℝ) + 1) * θ ^ k ≤ (1 - θ)⁻¹ := by
    calc _ = ∑ _j ∈ range (k + 1), θ ^ k := by simp
      _ ≤ ∑ j ∈ range (k + 1), θ ^ j := sum_le_sum fun j hj => pow_le_pow_of_le_one t0 t1.le (by have := mem_range.mp hj; omega)
      _ ≤ ∑' j, θ ^ j := (summable_geometric_of_lt_one t0 t1).sum_le_tsum _ fun _ _ => by positivity
      _ = _ := tsum_geometric_of_lt_one t0 t1
  have b : 0 ≤ θ ^ k := by positivity
  rw [div_eq_mul_inv]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) b]

omit [DecidableEq ι] in
/-- **Division by small divisors** costs g(2/(1-θ))^T and the factor θ^T of the radius. -/
theorem sd_norm {ρ θ g : ℝ} (t0 : 0 ≤ θ) (t1 : θ < 1) (g0 : 0 ≤ g) (T : ℕ) {F G : Ser (ι ⊕ ι)}
    (h : ∀ p, ‖coeff p F‖ ≤ g * ((∑ i, p i : ℕ) + 2 : ℝ) ^ T * ‖coeff p G‖) :
    nc (Wb (ρ * θ ^ T)) F ≤ ENNReal.ofReal (g * (2 / (1 - θ)) ^ T) * nc (Wb ρ) G := by
  rw [nc, nc, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [Wb_scale (pow_nonneg t0 T)]
  set k := ∑ i, p i
  have d : 0 < 1 - θ := by linarith
  calc _ ≤ ENNReal.ofReal (g * ((k : ℕ) + 2 : ℝ) ^ T * ‖coeff p G‖) * (Wb ρ p * ENNReal.ofReal ((θ ^ T) ^ k)) := by
        refine mul_le_mul' ?_ le_rfl; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h p)
    _ = ENNReal.ofReal (g * (((k : ℕ) + 2 : ℝ) * θ ^ k) ^ T) * (‖coeff p G‖ₑ * Wb ρ p) := by
        have e : ENNReal.ofReal (g * (((k : ℕ) + 2 : ℝ) * θ ^ k) ^ T) = ENNReal.ofReal (g * ((k : ℕ) + 2 : ℝ) ^ T) * ENNReal.ofReal ((θ ^ T) ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k T]; ring
        rw [e, ENNReal.ofReal_mul (by positivity), ofReal_norm]; ring
    _ ≤ _ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        gcongr; exact lin_geo t0 t1 k

/-- the resonant part of a vector of series -/
noncomputable def resv (t : Matrix (ι ⊕ ι) Unit (Ser (ι ⊕ ι))) : Matrix (ι ⊕ ι) Unit (Ser (ι ⊕ ι)) := fun a u => pr wt (chi a) (t a u)

section
variable {lam : ι → ℂ} (hn : ∀ i, ‖lam i‖ = 1) (hl : ∀ i, lam i ≠ 0) {g : ℝ} (g0 : 0 ≤ g) {T : ℕ} (hd : Dio lam g T)
include g0 hd
omit [DecidableEq ι] in
theorem dio_inv {s : ι → ℤ} (hs : s ≠ 0) {k : ℕ} (hk : l1 s ≤ k + 2) : ‖pw lam s - 1‖⁻¹ ≤ g * ((k : ℝ) + 2) ^ T := by
  have a := hd s hs
  have n0 : 0 < ‖pw lam s - 1‖ := by
    rcases (norm_nonneg (pw lam s - 1)).eq_or_lt with h | h
    · rw [← h, mul_zero] at a; norm_num at a
    · exact h
  rw [inv_le_iff_one_le_mul₀ n0]
  refine a.trans ?_
  have : (l1 s : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hk
  gcongr
omit [DecidableEq ι] in
theorem dio_ne {s : ι → ℤ} (hs : s ≠ 0) : pw lam s ≠ 1 := fun h => by
  have := hd s hs; rw [h, sub_self, norm_zero, mul_zero] at this; norm_num at this

include hn hl
/-- **The homological equation** V⁺ = ΛV + t - o, o the resonant part of t. -/
theorem solve_coh {ρ θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ < 1) (t : Matrix (ι ⊕ ι) Unit (Ser (ι ⊕ ι))) :
    ∃ V : Matrix (ι ⊕ ι) Unit (Ser (ι ⊕ ι)), up (rot hl) V = LM lam * V + t - resv t ∧
      (∀ a u, nc (Wb (ρ * θ ^ T)) (V a u) ≤ ENNReal.ofReal (g * (2 / (1 - θ)) ^ T) * nc (Wb ρ) (t a u)) ∧
      ∀ a u p, coeff p (t a u) = 0 → coeff p (V a u) = 0 := by
  let V : Matrix (ι ⊕ ι) Unit (Ser (ι ⊕ ι)) := fun a u p => if wt p = chi a then 0 else coeff p (t a u) / (pw lam (wt p) - lamv lam a)
  have cV : ∀ a u p, coeff p (V a u) = if wt p = chi a then 0 else coeff p (t a u) / (pw lam (wt p) - lamv lam a) := fun _ _ _ => rfl
  have fac : ∀ (a : ι ⊕ ι) p, pw lam (wt p) - lamv lam a = lamv lam a * (pw lam (wt p - chi a) - 1) := fun a p => by
    rw [sub_eq_add_neg (wt p), pw_add hl, pw_neg hl, pw_chi hl]
    have := lamv_ne hl a; field_simp
  refine ⟨V, Matrix.ext fun a u => MvPowerSeries.ext fun p => ?_, fun a u => sd_norm t0 t1 g0 T fun p => ?_,
    fun a u p hp => by rw [cV, hp, zero_div, ite_self]⟩
  · rw [up, Matrix.map_apply, coeff_rot, Matrix.sub_apply, Matrix.add_apply, LM, Matrix.diagonal_mul, map_sub, map_add, coeff_C_mul, resv, coeff_pr, cV]
    split_ifs with h
    · simp
    · have : pw lam (wt p) - lamv lam a ≠ 0 := by
        rw [fac]; exact mul_ne_zero (lamv_ne hl a) (sub_ne_zero.mpr (dio_ne g0 hd (sub_ne_zero.mpr h)))
      field_simp; ring
  · rw [cV]
    split_ifs with h
    · rw [norm_zero]; positivity
    · rw [norm_div, fac, norm_mul, ← pw_chi hl, pw_norm hn, one_mul, div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right (dio_inv g0 hd (sub_ne_zero.mpr h) ?_) (norm_nonneg _)
      have a1 := l1_add (wt p) (-chi a)
      have a2 := l1_wt p
      rw [l1_neg, l1_chi, ← sub_eq_add_neg] at a1; omega

/-- **The form minus its torus average** is controlled by its non-invariance DM. -/
theorem avg_bound {ρ θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ < 1) (Om DM : Matrix (ι ⊕ ι) (ι ⊕ ι) (Ser (ι ⊕ ι)))
    (h : Om - (LiM lam).transpose * dn (rot hl) Om * LiM lam = DM) (a b : ι ⊕ ι) :
    nc (Wb (ρ * θ ^ T)) ((Om - avg wt chi Om) a b) ≤ ENNReal.ofReal (g * (2 / (1 - θ)) ^ T) * nc (Wb ρ) (DM a b) := by
  have eL : (Matrix.diagonal fun a => (C ((nuc hl) (chi a)) : Ser (ι ⊕ ι))) = LiM lam := by
    rw [LiM]; congr 1; funext a; exact congrArg (fun x : ℂ => C x⁻¹) (pw_chi hl a)
  have od := om_divisor wt chi (rot hl) (nuc hl) (coeff_rot_symm hl) Om DM (by rw [eL]; exact h)
  have ne : ∀ p, wt p ≠ -(chi a + chi b) → wt p + chi a + chi b ≠ 0 := fun p hp h => hp (by rw [add_assoc] at h; exact eq_neg_of_add_eq_zero_left h)
  have inv1 : ∀ s, (nuc hl) s = pw lam (-s) := fun s => (pw_neg hl s).symm
  refine sd_norm t0 t1 g0 T fun p => ?_
  rw [od a b p fun hp => by rw [inv1]; exact dio_ne g0 hd (neg_ne_zero.mpr (ne p hp))]
  split_ifs with hp
  · rw [norm_zero]; positivity
  · rw [norm_div, inv1, ← norm_neg (1 - _), neg_sub, div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right (dio_inv g0 hd (neg_ne_zero.mpr (ne p hp)) ?_) (norm_nonneg _)
    have a1 := l1_add (wt p + chi a) (chi b)
    have a2 := l1_add (wt p) (chi a)
    have a3 := l1_wt p
    rw [l1_chi] at a1 a2; rw [l1_neg]; omega
end

omit [Fintype ι] in
/-- resonant exponents of covector type -/
theorem wt_res {p : ι ⊕ ι →₀ ℕ} {a : ι ⊕ ι} (h : wt p = -chi a) : ∃ t : ι →₀ ℕ, p + Finsupp.single a 1 = jk (t, t) := by
  refine ⟨Finsupp.comapDomain Sum.inl (p + Finsupp.single a 1) Sum.inl_injective.injOn, ?_⟩
  ext i
  have e : ∀ i, (p (Sum.inl i) : ℤ) - p (Sum.inr i) = -chi a i := fun i => congrFun h i
  rcases i with i | i
  · simp [jk]
  · have := e i
    simp only [jk, Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr, Finsupp.comapDomain_apply, Finsupp.add_apply, Finsupp.single_apply]
    rcases a with a | a <;> simp only [chi, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.single_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false] at this ⊢ <;>
      by_cases hi : i = a <;> simp [hi, eq_comm] at this ⊢ <;> omega

/-- no resonant terms in G, given the averages of x_a G -/
theorem pr_zero_of_average {G : Ser (ι ⊕ ι)} {a : ι ⊕ ι} (h : ∀ t : ι →₀ ℕ, coeff (jk (t, t)) (X a * G) = 0) : pr wt (-chi a) G = 0 := by
  ext p
  rw [coeff_pr, map_zero]
  split_ifs with hp
  · obtain ⟨t, ht⟩ := wt_res hp
    have := h t
    rw [← ht, X, add_comm, coeff_add_monomial_mul, one_mul] at this
    exact this
  · rfl

theorem nc_matmul {β l m n : Type*} [Fintype m] {P : (β →₀ ℕ) → ℝ≥0∞} (hP : IsW P) {A : Matrix l m (Ser β)} {B : Matrix m n (Ser β)}
    {a b : ℝ≥0∞} (ha : ∀ i j, nc P (A i j) ≤ a) (hb : ∀ i j, nc P (B i j) ≤ b) (i j) : nc P ((A * B) i j) ≤ Fintype.card m * a * b := by
  rw [Matrix.mul_apply]
  refine (nc_sum _ _).trans ((sum_le_sum fun k _ => (nc_mul hP _ _).trans (mul_le_mul' (ha i k) (hb k j))).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

theorem nc_pr {P : (ι ⊕ ι →₀ ℕ) → ℝ≥0∞} (g : ι → ℤ) (F : Ser (ι ⊕ ι)) : nc P (pr wt g F) ≤ nc P F :=
  nc_le fun p => by rw [coeff_pr]; split_ifs <;> simp

/-- **The obstruction is quadratic**: a product of the non-invariance and the covector g. -/
theorem obstruction_bound {P : (ι ⊕ ι →₀ ℕ) → ℝ≥0∞} (hP : IsW P) {Om W Wa : Matrix (ι ⊕ ι) (ι ⊕ ι) (Ser (ι ⊕ ι))} (wl : W * Om = 1)
    (l : Wa * avg wt chi Om = 1) (r : avg wt chi Om * Wa = 1) (G : Matrix (ι ⊕ ι) Unit (Ser (ι ⊕ ι)))
    (hg : ∀ a i, pr wt (-chi a) (G a i) = 0) {c d e : ℝ≥0∞} (h1 : ∀ i j, nc P (W i j) ≤ c) (h2 : ∀ i j, nc P (Wa i j) ≤ c)
    (h3 : ∀ i j, nc P ((Om - avg wt chi Om) i j) ≤ d) (h4 : ∀ i j, nc P (G i j) ≤ e) (a i) :
    nc P (pr wt (chi a) ((W * G) a i)) ≤ (Fintype.card (ι ⊕ ι) : ℝ≥0∞) ^ 3 * c ^ 2 * (d * e) := by
  rw [obstruction_quadratic wt chi wl l r G hg a i]
  refine (nc_pr _ _).trans ?_
  rw [nc_neg]
  exact (nc_matmul hP (nc_matmul hP (nc_matmul hP h1 h3) h2) h4 a i).trans (le_of_eq (by ring))
end Treschev.N
#print axioms Treschev.N.solve_coh
#print axioms Treschev.N.avg_bound
#print axioms Treschev.N.obstruction_bound
#print axioms Treschev.N.pr_zero_of_average
