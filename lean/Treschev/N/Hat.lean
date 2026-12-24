import Treschev.N.Taylor
/-! # n dimensions: the lift T ↦ T(w+t)

T(w+t) is a series in the old variables and in extra variables t. One bound of its norm gives bounds for all
derivatives of T along w and all Taylor remainders. -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {α β κ : Type*} [Fintype α] [Fintype κ]

/-- the exponents of x and of t -/
noncomputable def xe (N : α ⊕ κ →₀ ℕ) : α →₀ ℕ := (Finsupp.sumFinsuppAddEquivProdFinsupp N).1
noncomputable def te (N : α ⊕ κ →₀ ℕ) : κ →₀ ℕ := (Finsupp.sumFinsuppAddEquivProdFinsupp N).2
omit [Fintype α] [Fintype κ] in
theorem xe_apply (N : α ⊕ κ →₀ ℕ) (a) : xe N a = N (Sum.inl a) := by simp [xe]
omit [Fintype α] [Fintype κ] in
theorem te_apply (N : α ⊕ κ →₀ ℕ) (a) : te N a = N (Sum.inr a) := by simp [te]
omit [Fintype α] [Fintype κ] in
theorem xe_add (N M : α ⊕ κ →₀ ℕ) : xe (N + M) = xe N + xe M := by ext i; simp [xe_apply]
omit [Fintype α] [Fintype κ] in
theorem te_add (N M : α ⊕ κ →₀ ℕ) : te (N + M) = te N + te M := by ext i; simp [te_apply]

/-- the weight P(p) y^|M| of x^p t^M -/
noncomputable def Ph (P : (α →₀ ℕ) → ℝ≥0∞) (y : ℝ≥0∞) (N : α ⊕ κ →₀ ℕ) : ℝ≥0∞ := P (xe N) * y ^ (te N).degree
omit [Fintype α] [Fintype κ] in
theorem isW_Ph {P : (α →₀ ℕ) → ℝ≥0∞} (hP : IsW P) {y : ℝ≥0∞} (hy : y ≠ ⊤) : IsW (Ph (κ := κ) P y) where
  zero := by simp [Ph, xe, te, hP.zero]
  add a b := by
    rw [Ph, Ph, Ph, xe_add, te_add, map_add, pow_add]
    calc _ ≤ (P (xe a) * P (xe b)) * (y ^ (te a).degree * y ^ (te b).degree) := mul_le_mul' (hP.add _ _) le_rfl
      _ = _ := by ring
  fin a := ENNReal.mul_ne_top (hP.fin _) (ENNReal.pow_ne_top hy)
omit [Fintype α] [Fintype κ] in
theorem Ph_mono {P : (α →₀ ℕ) → ℝ≥0∞} {y y' : ℝ≥0∞} (h : y ≤ y') (N : α ⊕ κ →₀ ℕ) : Ph P y N ≤ Ph P y' N := by
  unfold Ph; gcongr

theorem split_sum (b : α → Ser β) (τ : κ → Ser β) (N : α ⊕ κ →₀ ℕ) :
    ∏ i, Sum.elim b τ i ^ N i = (∏ a, b a ^ xe N a) * ∏ s, τ s ^ te N s := by
  rw [Fintype.prod_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, xe_apply, te_apply]
omit [Fintype α] in
theorem prod_zero (M : κ →₀ ℕ) : ∏ s : κ, (0 : Ser β) ^ M s = if M = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp h
    exact prod_eq_zero (mem_univ s) (zero_pow (by simpa using hs))

theorem hs_sum {b : α → Ser β} {τ : κ → Ser β} (h : ∀ i, constantCoeff (b i) = 0) (h' : ∀ i, constantCoeff (τ i) = 0) :
    HasSubst (Sum.elim b τ) := hasSubst_of_constantCoeff_zero (by rintro (i | i); exacts [h i, h' i])

section ev
variable {P : (α →₀ ℕ) → ℝ≥0∞} {P' : (β →₀ ℕ) → ℝ≥0∞} (hP' : IsW P') {b : α → Ser β} {τ : κ → Ser β} {x y : ℝ≥0∞}
  (b0 : ∀ i, constantCoeff (b i) = 0) (τ0 : ∀ i, constantCoeff (τ i) = 0)
  (hb : ∀ p : α →₀ ℕ, nc P' (∏ a, b a ^ p a) ≤ P p) (hτ : ∀ s, nc P' (τ s) ≤ x * y) (hx : x ≤ 1)
include hP' b0 τ0 hb hτ

omit b0 τ0 in
theorem ev_mono (N : α ⊕ κ →₀ ℕ) : nc P' ((∏ a, b a ^ xe N a) * ∏ s, τ s ^ te N s) ≤ x ^ (te N).degree * Ph P y N := by
  refine (nc_mul hP' _ _).trans ((mul_le_mul' (hb _) ((nc_prod hP' _ _).trans (Finset.prod_le_prod fun s _ =>
    (nc_pow hP' _ _).trans (pow_le_pow_left' (hτ s) _)))).trans (le_of_eq ?_))
  rw [prod_pow_eq_pow_sum, Ph, Finsupp.degree_eq_sum, mul_pow]; ring

include hx
/-- evaluation at t = τ -/
theorem ev_zero (H : Ser (α ⊕ κ)) : nc P' (subst (Sum.elim b τ) H) ≤ nc (Ph P y) H := by
  have := (Loc.sb (hs_sum b0 τ0)).norm (P := P') (Q := Ph P y) (B := 1) (fun N => ?_) H
  · rwa [one_mul, sb_apply] at this
  rw [sb_mono, split_sum]
  exact (ev_mono hP' hb hτ N).trans (mul_le_mul' (pow_le_one' hx _) le_rfl)

theorem ev_one (H : Ser (α ⊕ κ)) : nc P' (subst (Sum.elim b τ) H - subst (Sum.elim b 0) H) ≤ x * nc (Ph P y) H := by
  have h0 : HasSubst (Sum.elim b (0 : κ → Ser β)) := hs_sum b0 fun _ => map_zero _
  have := ((Loc.sb (hs_sum b0 τ0)).sub (Loc.sb h0)).norm (P := P') (Q := Ph P y) (B := x) (fun N => ?_) H
  · simpa only [LinearMap.sub_apply, sb_apply] using this
  rw [LinearMap.sub_apply, sb_mono, sb_mono, split_sum, split_sum]
  simp only [Pi.zero_apply]; rw [prod_zero]
  split_ifs with h
  · rw [h]; simp [nc_zero]
  · rw [mul_zero, sub_zero]
    refine (ev_mono hP' hb hτ N).trans (mul_le_mul' ?_ le_rfl)
    exact (pow_le_pow_right_of_le_one' hx (Nat.one_le_iff_ne_zero.mpr fun hd => h ((Finsupp.degree_eq_zero_iff _).mp hd))).trans_eq (pow_one _)

theorem ev_two (H : Ser (α ⊕ κ)) : nc P' (subst (Sum.elim b τ) H - subst (Sum.elim b 0) H - ∑ s, τ s * subst (Sum.elim b 0) (D (Sum.inr s) H)) ≤
    x ^ 2 * nc (Ph P y) H := by
  classical
  have h0 : HasSubst (Sum.elim b (0 : κ → Ser β)) := hs_sum b0 fun _ => map_zero _
  have := (((Loc.sb (hs_sum b0 τ0)).sub (Loc.sb h0)).sub (Loc.sum univ (fun s => mulL (τ s) ∘ₗ sb h0 ∘ₗ D (Sum.inr s)) fun s =>
    (Loc.mulL _).comp ((Loc.sb h0).comp (Loc.D _)))).norm (P := P') (Q := Ph P y) (B := x ^ 2) (fun N => ?_) H
  · simpa only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply, mulL_apply, sb_apply] using this
  have dm : ∀ s : κ, sb h0 (D (Sum.inr s) (monomial N (1 : ℂ))) = (N (Sum.inr s) : ℂ) • ((∏ a, b a ^ xe N a) * if te N - Finsupp.single s 1 = 0 then 1 else 0) := fun s => by
    rw [D_apply, ← MvPolynomial.coe_monomial, pderiv_coe, MvPolynomial.pderiv_monomial, MvPolynomial.coe_monomial, one_mul,
      show monomial (N - Finsupp.single (Sum.inr s) 1) ((N (Sum.inr s) : ℕ) : ℂ) = ((N (Sum.inr s) : ℕ) : ℂ) • monomial (N - Finsupp.single (Sum.inr s) 1) (1 : ℂ) by
        rw [← map_smul, smul_eq_mul, mul_one], LinearMap.map_smul, sb_mono, split_sum]
    simp only [Pi.zero_apply]; rw [prod_zero]
    have a : xe (N - Finsupp.single (Sum.inr s) 1) = xe N := by ext a; simp [xe_apply]
    have c : te (N - Finsupp.single (Sum.inr s) 1) = te N - Finsupp.single s 1 := by
      ext a; simp [te_apply, Finsupp.single_apply]
    rw [a, c]; split_ifs <;> rfl
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply, mulL_apply]
  rw [sb_mono, sb_mono, split_sum, split_sum]
  simp only [dm, Pi.zero_apply]; rw [prod_zero]
  rcases Nat.lt_or_ge (te N).degree 2 with hd | hd
  · -- remainder vanishes
    rcases Nat.lt_or_ge (te N).degree 1 with h1 | h1
    · have : te N = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
      have z : ∀ s, N (Sum.inr s) = 0 := fun s => by rw [← te_apply, this]; rfl
      simp [this, z, nc_zero]
    · obtain ⟨s, hs⟩ : ∃ s, te N = Finsupp.single s 1 := by
        have k0 : te N ≠ 0 := fun h => by rw [h] at h1; simp at h1
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp k0
        have le : Finsupp.single i 1 ≤ te N := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (by simpa using hi))
        have d : (te N - Finsupp.single i 1).degree + 1 = (te N).degree := by
          conv_rhs => rw [← tsub_add_cancel_of_le le, map_add]
          simp
        have := (Finsupp.degree_eq_zero_iff _).mp (show (te N - Finsupp.single i 1).degree = 0 by omega)
        exact ⟨i, by rw [← tsub_add_cancel_of_le le, this, zero_add]⟩
      have z : ∀ r, N (Sum.inr r) = if s = r then 1 else 0 := fun r => by
        rw [← te_apply, hs]; by_cases h : s = r
        · subst h; simp
        · simp [h, Ne.symm h]
      have ne : (Finsupp.single s 1 : κ →₀ ℕ) ≠ 0 := by simp
      rw [hs, ite_eq_right ne, mul_zero, sub_zero, sum_eq_single s (fun r _ hr => by rw [z, ite_eq_right hr.symm]; simp) (by simp), z, ite_eq_left rfl,
        tsub_self, ite_eq_left rfl, prod_eq_single s (fun r _ hr => by simp [hr.symm]) (by simp)]
      rw [Finsupp.single_eq_same, pow_one, Nat.cast_one, one_smul, mul_one, mul_comm, sub_self, nc_zero]; exact zero_le
  · have ne : te N ≠ 0 := fun h => by rw [h] at hd; simp at hd
    rw [ite_eq_right ne, mul_zero, sub_zero, sum_eq_zero, sub_zero]
    · exact (ev_mono hP' hb hτ N).trans (mul_le_mul' (pow_le_pow_right_of_le_one' hx hd) le_rfl)
    · intro s _
      by_cases hs : te N s = 0
      · rw [te_apply] at hs; rw [hs]; simp
      · have : te N - Finsupp.single s 1 ≠ 0 := fun h => by
          have le : Finsupp.single s 1 ≤ te N := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hs)
          have : te N = Finsupp.single s 1 := by rw [← tsub_add_cancel_of_le le, h, zero_add]
          rw [this] at hd; simp at hd
        rw [ite_eq_right this]; simp
end ev

/-! ### The lift -/
noncomputable def xl (a : α) : Ser (α ⊕ κ) := X (Sum.inl a)
noncomputable def tr (s : κ) : Ser (α ⊕ κ) := X (Sum.inr s)
omit [Fintype α] [Fintype κ] in
theorem xl0 (a : α) : constantCoeff (xl a : Ser (α ⊕ κ)) = 0 := constantCoeff_X _
omit [Fintype α] [Fintype κ] in
theorem tr0 (s : κ) : constantCoeff (tr s : Ser (α ⊕ κ)) = 0 := constantCoeff_X _
/-- a series in x as a series in x, t -/
noncomputable def em (F : Ser α) : Ser (α ⊕ κ) := subst xl F
omit [Fintype κ] in
theorem hs_xl : HasSubst (xl : α → Ser (α ⊕ κ)) := hasSubst_of_constantCoeff_zero xl0
omit [Fintype κ] in
theorem em0 {F : Ser α} (h : constantCoeff F = 0) : constantCoeff (em F : Ser (α ⊕ κ)) = 0 := constantCoeff_subst_eq_zero hs_xl xl0 h

theorem mono_prod {σ : Type*} [Fintype σ] (N : σ →₀ ℕ) : ∏ i, (X i : Ser σ) ^ N i = monomial N 1 := by
  have h := sb_mono (ι := σ) (a := (X : σ → Ser σ)) HasSubst.X N
  rw [sb_apply, subst_self] at h; exact h.symm

theorem xl_prod (P : (α →₀ ℕ) → ℝ≥0∞) (y : ℝ≥0∞) (p : α →₀ ℕ) : nc (Ph (κ := κ) P y) (∏ a, xl a ^ p a) ≤ P p := by
  have e : ∏ a, (xl a : Ser (α ⊕ κ)) ^ p a = monomial (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (p, 0)) 1 := by
    rw [← mono_prod, Fintype.prod_sum_type]; simp [xl]
  rw [e, nc_monomial, Ph]; simp [xe, te]
omit [Fintype α] [Fintype κ] in
theorem nc_tr {P : (α →₀ ℕ) → ℝ≥0∞} (hP : IsW P) (y : ℝ≥0∞) (s : κ) : nc (Ph P y) (tr s) = y := by
  rw [tr, X, nc_monomial, Ph]
  have a : xe (Finsupp.single (Sum.inr s) 1 : α ⊕ κ →₀ ℕ) = 0 := by ext; simp [xe_apply]
  have b : te (Finsupp.single (Sum.inr s) 1 : α ⊕ κ →₀ ℕ) = Finsupp.single s 1 := by
    classical
    ext; simp [te_apply, Finsupp.single_apply]
  rw [a, b, hP.zero]; simp
theorem nc_em (P : (α →₀ ℕ) → ℝ≥0∞) (y : ℝ≥0∞) (F : Ser α) : nc (Ph (κ := κ) P y) (em F) ≤ nc P F := by
  have := (Loc.sb hs_xl).norm (P := Ph (κ := κ) P y) (Q := P) (B := 1) (fun N => by rw [sb_mono, one_mul]; exact xl_prod P y N) F
  rwa [one_mul, sb_apply] at this

/-- T(w+t) -/
noncomputable def hat (w : κ → Ser α) (T : Ser κ) : Ser (α ⊕ κ) := subst (fun s => em (w s) + tr s) T
variable {w : κ → Ser α} (w0 : ∀ s, constantCoeff (w s) = 0)
include w0
theorem hw0 (s : κ) : constantCoeff (em (w s) + tr s : Ser (α ⊕ κ)) = 0 := by rw [map_add, em0 (w0 s), tr0, add_zero]
theorem ev_hat {ω : κ → Ser α} (ω0 : ∀ s, constantCoeff (ω s) = 0) (T : Ser κ) : subst (Sum.elim X ω) (hat w T) = subst (w + ω) T := by
  have h1 : HasSubst (fun s => em (w s) + tr s : κ → Ser (α ⊕ κ)) := hasSubst_of_constantCoeff_zero (hw0 w0)
  have h2 : HasSubst (Sum.elim X ω : α ⊕ κ → Ser α) := hs_sum (fun _ => constantCoeff_X _) ω0
  rw [hat, subst_comp_subst_apply h1 h2]
  congr 1; funext s
  rw [subst_add h2, em, subst_comp_subst_apply hs_xl h2, tr, subst_X h2]
  have : (fun a => subst (Sum.elim X ω) (xl a : Ser (α ⊕ κ))) = (X : α → Ser α) := funext fun a => by rw [xl, subst_X h2]; rfl
  rw [this, subst_self]; rfl
theorem ev_hat0 (T : Ser κ) : subst (Sum.elim X 0) (hat w T) = subst w T := by
  have := ev_hat w0 (ω := 0) (fun _ => map_zero _) T
  rwa [add_zero] at this
theorem D_hat (s : κ) (T : Ser κ) : D (Sum.inr s) (hat w T) = hat w (D s T) := by
  classical
  have h1 : HasSubst (fun s => em (w s) + tr s : κ → Ser (α ⊕ κ)) := hasSubst_of_constantCoeff_zero (hw0 w0)
  rw [hat, chain h1, sum_eq_single s]
  · have : D (Sum.inr s) (em (w s) + tr s : Ser (α ⊕ κ)) = 1 := by
      rw [map_add, em, chain hs_xl, sum_eq_zero fun a _ => ?_, zero_add, tr, D_apply, pderiv_X_self]
      rw [xl, D_apply, pderiv_X_of_ne (by simp), zero_mul]
    rw [this, one_mul]; rfl
  · intro r _ hr
    have : D (Sum.inr s) (em (w r) + tr r : Ser (α ⊕ κ)) = 0 := by
      rw [map_add, em, chain hs_xl, sum_eq_zero fun a _ => ?_, zero_add, tr, D_apply, pderiv_X_of_ne (by simpa using hr)]
      rw [xl, D_apply, pderiv_X_of_ne (by simp), zero_mul]
    rw [this, zero_mul]
  · simp

section bounds
variable {P : (α →₀ ℕ) → ℝ≥0∞} (hP : IsW P) {y K : ℝ≥0∞} {T : Ser κ} (hT : nc (Ph P y) (hat w T) ≤ K)
include hP hT
omit [Fintype κ] w0 hP hT in
theorem X_prod (p : α →₀ ℕ) : nc P (∏ a, (X a : Ser α) ^ p a) ≤ P p := by
  rw [mono_prod, nc_monomial]; simp

/-- the value of T -/
theorem val_bound : nc P (subst w T) ≤ K := by
  rw [← ev_hat0 w0]
  exact (ev_zero (x := 1) (y := y) hP (fun _ => constantCoeff_X _) (fun _ => map_zero _) X_prod (fun s => (nc_zero (P := P)).le.trans zero_le) le_rfl _).trans hT
/-- **First-order remainder** -/
theorem rem_one {ω : κ → Ser α} (ω0 : ∀ s, constantCoeff (ω s) = 0) {x : ℝ≥0∞} (hx : x ≤ 1) (hω : ∀ s, nc P (ω s) ≤ x * y) :
    nc P (subst (w + ω) T - subst w T) ≤ x * K := by
  rw [← ev_hat w0 ω0, ← ev_hat0 w0]
  exact (ev_one hP (fun _ => constantCoeff_X _) ω0 X_prod hω hx _).trans (mul_le_mul' le_rfl hT)
/-- **Second-order remainder** -/
theorem rem_two {ω : κ → Ser α} (ω0 : ∀ s, constantCoeff (ω s) = 0) {x : ℝ≥0∞} (hx : x ≤ 1) (hω : ∀ s, nc P (ω s) ≤ x * y) :
    nc P (subst (w + ω) T - subst w T - ∑ s, ω s * subst w (D s T)) ≤ x ^ 2 * K := by
  have := (ev_two hP (fun _ => constantCoeff_X _) ω0 X_prod hω hx (hat w T)).trans (mul_le_mul' le_rfl hT)
  simpa only [ev_hat w0 ω0, D_hat w0, ev_hat0 w0] using this
/-- **Cauchy estimate in t** -/
theorem hat_D (y0 : y ≠ 0) (yt : y ≠ ⊤) (s : κ) : nc (Ph P (y / 2)) (hat w (D s T)) ≤ y⁻¹ * K := by
  classical
  rw [← D_hat w0]
  refine le_trans ((Loc.D (Sum.inr s)).norm (Q := Ph P y) (B := y⁻¹) (fun N => ?_) _) (mul_le_mul' le_rfl hT)
  rw [D_apply, ← MvPolynomial.coe_monomial, pderiv_coe, MvPolynomial.pderiv_monomial, MvPolynomial.coe_monomial, one_mul, nc_monomial]
  rcases Nat.eq_zero_or_pos (N (Sum.inr s)) with h | h
  · simp [h]
  have a : xe (N - Finsupp.single (Sum.inr s) 1) = xe N := by ext a; simp [xe_apply]
  obtain ⟨M, hM⟩ : ∃ M : κ →₀ ℕ, te N = M + Finsupp.single s 1 :=
    ⟨te N - Finsupp.single s 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by rw [te_apply]; exact h))).symm⟩
  have c : te (N - Finsupp.single (Sum.inr s) 1) = M := by
    have : te (N - Finsupp.single (Sum.inr s) 1) = te N - Finsupp.single s 1 := by ext a; simp [te_apply, Finsupp.single_apply]
    rw [this, hM, add_tsub_cancel_right]
  have n : N (Sum.inr s) = M s + 1 := by rw [← te_apply, hM]; simp
  have k : ‖((N (Sum.inr s) : ℕ) : ℂ)‖ₑ ≤ 2 ^ M.degree := by
    rw [n, ← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
    have : M s + 1 ≤ 2 ^ M.degree := (Nat.succ_le_succ (Finsupp.le_degree s M)).trans (Nat.lt_two_pow_self)
    exact_mod_cast this
  rw [Ph, Ph, a, c, hM, map_add, Finsupp.degree_single, pow_succ]
  calc _ ≤ 2 ^ M.degree * (P (xe N) * (y / 2) ^ M.degree) := mul_le_mul' k le_rfl
    _ = P (xe N) * (2 * (y / 2)) ^ M.degree := by rw [mul_pow]; ring
    _ = P (xe N) * y ^ M.degree * (y⁻¹ * y) := by
        rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top, ENNReal.inv_mul_cancel y0 yt, mul_one]
    _ = _ := by ring
end bounds

omit w0 in
/-- the part of H depending on t gains a factor when t is scaled down -/
theorem gain_scale {P : (α →₀ ℕ) → ℝ≥0∞} (hP : IsW P) {x y : ℝ≥0∞} (hx : x ≤ 1) (hy : y ≠ ⊤) (H : Ser (α ⊕ κ)) :
    nc (Ph P (x * y)) (H - em (subst (Sum.elim X 0) H)) ≤ x * nc (Ph P y) H := by
  have xy : x * y ≠ ⊤ := ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hx) hy
  have := ev_one (P := P) (isW_Ph (κ := κ) hP xy) (b := xl) (τ := tr) (x := x) (y := y) xl0 tr0 (xl_prod P _) (fun s => (nc_tr hP _ s).le) hx H
  have e1 : (Sum.elim xl tr : α ⊕ κ → Ser (α ⊕ κ)) = X := by funext i; rcases i with i | i <;> rfl
  have h2 : HasSubst (Sum.elim X 0 : α ⊕ κ → Ser α) := hs_sum (fun _ => constantCoeff_X _) fun _ => map_zero _
  have e2 : em (subst (Sum.elim X 0) H) = subst (Sum.elim xl (0 : κ → Ser (α ⊕ κ))) H := by
    rw [em, subst_comp_subst_apply h2 hs_xl]; congr 1; funext i
    rcases i with i | i
    · exact subst_X hs_xl i
    · exact subst_zero' hs_xl
  rw [e1, subst_self] at this
  rw [e2]; exact this
end Treschev.N
#print axioms Treschev.N.rem_two
#print axioms Treschev.N.hat_D
#print axioms Treschev.N.gain_scale
