import Treschev.N.Conj
/-! # n dimensions: averaging the correction over the symmetries z ↔ w and (z_l,w_l) ↦ -(z_l,w_l) -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι]

/-! ### The swap -/
theorem hs_sw : HasSubst (fun s : ι ⊕ ι => (X s.swap : Ser (ι ⊕ ι))) := hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
/-- z ↔ w -/
noncomputable def sw : Ser (ι ⊕ ι) →ₗ[ℂ] Ser (ι ⊕ ι) := sb hs_sw
theorem sw_apply (F : Ser (ι ⊕ ι)) : sw F = subst (fun s : ι ⊕ ι => (X s.swap : Ser (ι ⊕ ι))) F := sb_apply hs_sw F
theorem sw_mul (F G : Ser (ι ⊕ ι)) : sw (F * G) = sw F * sw G := by
  rw [sw_apply, sw_apply, sw_apply, subst_mul hs_sw]
theorem sw_C (c : ℂ) : sw (C c : Ser (ι ⊕ ι)) = C c := by rw [sw_apply, subst_C]
theorem sw_X (s : ι ⊕ ι) : sw (X s) = X s.swap := by rw [sw_apply, subst_X hs_sw]
theorem sw_subst {κ : Type*} {w : κ → Ser (ι ⊕ ι)} (hw : HasSubst w) (F : Ser κ) : sw (subst w F) = subst (fun s => sw (w s)) F := by
  rw [sw_apply, subst_comp_subst_apply hw hs_sw]; congr 1; funext s; exact (sw_apply _).symm
/-- exponents under the swap -/
noncomputable def swe : (ι ⊕ ι →₀ ℕ) ≃ (ι ⊕ ι →₀ ℕ) := (Finsupp.domCongr (Equiv.sumComm ι ι)).toEquiv
theorem swe_apply (p : ι ⊕ ι →₀ ℕ) (s) : swe p s = p s.swap := rfl
theorem swe_swe (p : ι ⊕ ι →₀ ℕ) : swe (swe p) = p := by ext s; simp [swe_apply]
theorem sw_mono (N : ι ⊕ ι →₀ ℕ) : sw (monomial N 1) = monomial (swe N) 1 := by
  rw [sw, sb_mono, ← mono_prod]
  exact Fintype.prod_equiv (Equiv.sumComm ι ι) _ _ fun s => by simp [swe_apply]
theorem coeff_sw (F : Ser (ι ⊕ ι)) (p) : coeff p (sw F) = coeff (swe p) F := by
  classical
  obtain ⟨A, hA⟩ := (Loc.sb hs_sw).coeff_eq (L := sw) p
  have h2 : ∀ G : Ser (ι ⊕ ι), (∀ N ∈ A, coeff N G = 0) → coeff p (sw G) = 0 := fun G h => by
    rw [hA]; exact sum_eq_zero fun N hN => by rw [h N hN, zero_mul]
  rw [hA]
  have t : ∀ N, coeff p (sw (monomial N 1)) = if N = swe p then 1 else 0 := fun N => by
    rw [sw_mono, coeff_monomial]
    have : p = swe N ↔ N = swe p := ⟨fun h => by rw [h, swe_swe], fun h => by rw [h, swe_swe]⟩
    simp only [this]
  simp only [t, mul_ite, mul_one, mul_zero, sum_ite_eq']
  split_ifs with h
  · rfl
  · have := h2 (monomial (swe p) 1) fun N hN => by rw [coeff_monomial, ite_eq_right]; rintro rfl; exact h hN
    rw [t, ite_eq_left rfl] at this; exact absurd this one_ne_zero
theorem sw_sw (F : Ser (ι ⊕ ι)) : sw (sw F) = F := by ext p; rw [coeff_sw, coeff_sw, swe_swe]
theorem D_sw [DecidableEq ι] (s : ι ⊕ ι) (F : Ser (ι ⊕ ι)) : D s (sw F) = sw (D s.swap F) := by
  rw [sw_apply, chain hs_sw, sum_eq_single s.swap]
  · rw [Sum.swap_swap, D_apply, pderiv_X_self, one_mul, sw_apply]
  · intro r _ hr
    rw [D_apply, pderiv_X_of_ne (fun h => hr (by rw [← h, Sum.swap_swap])), zero_mul]
  · simp
theorem nc_sw (ρ : ℝ) (F : Ser (ι ⊕ ι)) : nc (Wb ρ) (sw F) = nc (Wb ρ) F := by
  rw [nc, nc, ← swe.tsum_eq]
  refine tsum_congr fun p => ?_
  rw [coeff_sw, swe_swe]; congr 1
  unfold Wb; congr 2
  ext i; simp [swe_apply, add_comm]
theorem degree_swe (p : ι ⊕ ι →₀ ℕ) : (swe p).degree = p.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
  exact Fintype.sum_equiv (Equiv.sumComm ι ι) _ _ fun s => by simp [swe_apply]
theorem Eqn.sw0 {n : ℕ} {F : Ser (ι ⊕ ι)} (h : Eqn n F 0) : Eqn n (sw F) 0 := fun p hp => by
  rw [coeff_sw, h _ (by rwa [degree_swe])]; simp

/-! ### The signs -/
/-- the sign vector on z and w -/
def ev (ε : ι → ℤˣ) : ι ⊕ ι → ℂ := Sum.elim (fun i => ((ε i : ℤ) : ℂ)) fun i => ((ε i : ℤ) : ℂ)
omit [Fintype ι] in
theorem ev_sq (ε : ι → ℤˣ) (s) : ev ε s * ev ε s = 1 := by
  rcases s with s | s <;> simp only [ev, Sum.elim_inl, Sum.elim_inr] <;> rcases Int.units_eq_one_or (ε s) with h | h <;> simp [h]
omit [Fintype ι] in
theorem CC (c d : ℂ) (F : Ser (ι ⊕ ι)) : C c * (C d * F) = C (c * d) * F := by rw [map_mul, mul_assoc]
omit [Fintype ι] in
theorem evC (ε : ι → ℤˣ) (s : ι ⊕ ι) (F : Ser (ι ⊕ ι)) : C (ev ε s) * (C (ev ε s) * F) = F := by rw [CC, ev_sq, map_one, one_mul]
omit [Fintype ι] in
theorem ev_norm (ε : ι → ℤˣ) (s) : ‖ev ε s‖ = 1 := by
  rcases s with s | s <;> simp only [ev, Sum.elim_inl, Sum.elim_inr] <;> rcases Int.units_eq_one_or (ε s) with h | h <;> simp [h]
noncomputable def sg (ε : ι → ℤˣ) : Ser (ι ⊕ ι) →+* Ser (ι ⊕ ι) := rescale (ev ε)
omit [Fintype ι] in
theorem sg_C (ε : ι → ℤˣ) (c : ℂ) : sg ε (C c) = C c := by
  classical
  ext x; rw [sg, coeff_rescale, coeff_C]; split_ifs with h
  · subst h; simp
  · simp
omit [Fintype ι] in
theorem sg_mul (ε ε' : ι → ℤˣ) (F : Ser (ι ⊕ ι)) : sg ε (sg ε' F) = sg (ε * ε') F := by
  rw [sg, sg, sg, rescale_rescale]; congr 2
  funext s; rcases s with s | s <;> simp [ev, mul_comm]
theorem nc_rescale {α : Type*} {v : α → ℂ} (hv : ∀ a, ‖v a‖ = 1) (P : (α →₀ ℕ) → ℝ≥0∞) (F : Ser α) : nc P (rescale v F) = nc P F :=
  tsum_congr fun p => by
    rw [coeff_rescale, enorm_mul, ← ofReal_norm (p.prod _), Finsupp.prod, norm_prod, prod_eq_one fun i _ => by rw [norm_pow, hv, one_pow],
      ENNReal.ofReal_one, one_mul]
omit [Fintype ι] in
theorem Eqn.sg0 {n : ℕ} (ε : ι → ℤˣ) {F : Ser (ι ⊕ ι)} (h : Eqn n F 0) : Eqn n (sg ε F) 0 := fun p hp => by
  rw [sg, coeff_rescale, h _ hp]; simp
/-- signs and swap commute -/
theorem sg_sw (ε : ι → ℤˣ) (F : Ser (ι ⊕ ι)) : sg ε (sw F) = sw (sg ε F) := by
  ext p; unfold sg; rw [coeff_rescale, coeff_sw, coeff_sw, coeff_rescale]; congr 1
  rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  exact Fintype.prod_equiv (Equiv.sumComm ι ι) _ _ fun s => by rcases s with s | s <;> simp [swe_apply, ev]

/-- **The symmetry of φ**: φ_i(w,z) = φ_i(z,w), φ_i is odd in (z_i,w_i) and even in the other pairs. -/
structure Sm (u : ι → Ser (ι ⊕ ι)) : Prop where
  sw : ∀ i, sw (u i) = u i
  sg : ∀ ε i, sg ε (u i) = C (ev ε (Sum.inl i)) * u i
theorem Sm.add {u v : ι → Ser (ι ⊕ ι)} (h : Sm u) (h' : Sm v) : Sm (u + v) where
  sw i := by rw [Pi.add_apply, map_add, h.sw, h'.sw]
  sg ε i := by rw [Pi.add_apply, map_add, h.sg, h'.sg, mul_add]
/-- the symmetry of S -/
structure SmS (S : Ser (ι ⊕ ι)) : Prop where
  sw : Treschev.N.sw S = S
  sg : ∀ ε, Treschev.N.sg ε S = S

variable [DecidableEq ι] {lam : ι → ℂ} (hn : ∀ i, ‖lam i‖ = 1) (hl : ∀ i, lam i ≠ 0) (S : Ser (ι ⊕ ι)) (φ : ι → Ser (ι ⊕ ι))

omit [DecidableEq ι] in
theorem sw_rot (F : Ser (ι ⊕ ι)) : sw (rot hl F) = (rot hl).symm (sw F) := by
  ext p; rw [coeff_sw, rot_symm, rot_apply, coeff_rescale, coeff_rescale, coeff_sw]; congr 1
  rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  exact Fintype.prod_equiv (Equiv.sumComm ι ι) _ _ fun s => by rcases s with s | s <;> simp [swe_apply, lamv]
omit [DecidableEq ι] in
theorem sw_rot_symm (F : Ser (ι ⊕ ι)) : sw ((rot hl).symm F) = rot hl (sw F) := by
  have := sw_rot hl (sw F)
  rw [sw_sw] at this
  rw [← this, sw_sw]
omit [Fintype ι] [DecidableEq ι] in
theorem sg_rot (ε : ι → ℤˣ) (F : Ser (ι ⊕ ι)) : sg ε (rot hl F) = rot hl (sg ε F) := by
  rw [sg, rot_apply, rot_apply, rescale_rescale, rescale_rescale, mul_comm]
omit [Fintype ι] [DecidableEq ι] in
theorem sg_rot_symm (ε : ι → ℤˣ) (F : Ser (ι ⊕ ι)) : sg ε ((rot hl).symm F) = (rot hl).symm (sg ε F) := by
  rw [sg, rot_symm, rot_symm, rescale_rescale, rescale_rescale, mul_comm]

/-- the linearized operator on vectors -/
noncomputable def Lop (u : ι → Ser (ι ⊕ ι)) (i : ι) : Ser (ι ⊕ ι) := Lin (rot hl) (hM hl S φ) (BM hl S φ) (col u) i ()

variable {S φ} (h0 : ∀ i, constantCoeff (φ i) = 0) (hS : SmS S) (hφ : Sm φ)
include hS in
/-- S(a,b) = S(b,a), with derivatives -/
theorem flip1 {a b : ι → Ser (ι ⊕ ι)} (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) (r : ι ⊕ ι) :
    subst (el a b) (D r S) = subst (el b a) (D r.swap S) := by
  have h2 := hs_el hb ha
  conv_lhs => rw [← hS.sw, D_sw, sw_apply, subst_comp_subst_apply hs_sw (hs_el ha hb)]
  congr 1; funext s; rw [subst_X (hs_el ha hb)]; rcases s with s | s <;> rfl
include hS in
theorem flip2 {a b : ι → Ser (ι ⊕ ι)} (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) (r s : ι ⊕ ι) :
    subst (el a b) (D s (D r S)) = subst (el b a) (D s.swap (D r.swap S)) := by
  conv_lhs => rw [← hS.sw, D_sw, D_sw, sw_apply, subst_comp_subst_apply hs_sw (hs_el ha hb)]
  congr 1; funext s; rw [subst_X (hs_el ha hb)]; rcases s with s | s <;> rfl

omit [DecidableEq ι] in
include hφ in
theorem sw_el (s : ι ⊕ ι) : sw (el φ (pl hl φ) s) = el φ (mi hl φ) s := by
  rcases s with s | s
  · exact hφ.sw s
  · change sw (rot hl (φ s)) = _; rw [sw_rot, hφ.sw]; rfl

include h0 hS hφ in
theorem err_sw (i : ι) : sw (Err hl S φ i) = Err hl S φ i := by
  have hw := hs_el h0 (pl0 hl φ h0)
  have k : ∀ r, sw (subst (el φ (pl hl φ)) (D r S)) = (rot hl).symm (subst (el φ (pl hl φ)) (D r.swap S)) := fun r => by
    rw [sw_subst hw, rot_back hl φ h0, funext (sw_el hl hφ), flip1 hS h0 (mi0 hl φ h0)]
  rw [err_eq hl S φ h0, map_add, sw_rot_symm, k, k, RingEquiv.apply_symm_apply, add_comm]; rfl

include h0 hS hφ in
theorem lop_sw (u : ι → Ser (ι ⊕ ι)) (i : ι) : Lop hl S φ (fun i => sw (u i)) i = sw (Lop hl S φ u i) := by
  have hw := hs_el h0 (pl0 hl φ h0)
  have k : ∀ r, sw (dT (el φ (pl hl φ)) (el u (pl hl u)) (D r S)) =
      (rot hl).symm (dT (el φ (pl hl φ)) (el (fun i => sw (u i)) (pl hl fun i => sw (u i))) (D r.swap S)) := fun r => by
    rw [dT, dT, map_sum, map_sum]
    refine Fintype.sum_equiv (Equiv.sumComm ι ι) _ _ fun s => ?_
    rw [sw_mul, map_mul, sw_subst hw, rot_back hl φ h0, funext (sw_el hl hφ), flip2 hS h0 (mi0 hl φ h0)]
    refine congrArg₂ (· * ·) ?_ rfl
    rcases s with s | s
    · exact ((rot hl).symm_apply_apply (sw (u s))).symm
    · exact sw_rot hl (u s)
  rw [Lop, Lop, lin_eq hl S φ h0, lin_eq hl S φ h0, map_add, sw_rot_symm, k, k, RingEquiv.apply_symm_apply, add_comm]; rfl

omit [DecidableEq ι] in
theorem sg_subst (ε : ι → ℤˣ) {w : ι ⊕ ι → Ser (ι ⊕ ι)} (hw : ∀ s, constantCoeff (w s) = 0) (h : ∀ s, sg ε (w s) = C (ev ε s) * w s)
    (F : Ser (ι ⊕ ι)) : sg ε (subst w F) = subst w (sg ε F) := by
  have h1 := hasSubst_of_constantCoeff_zero hw
  have h2 : HasSubst fun s => sg ε (w s) := hasSubst_of_constantCoeff_zero fun s => by rw [sg, const_rescale, hw]
  have h3 : HasSubst (ev ε • (X : ι ⊕ ι → Ser (ι ⊕ ι))) := HasSubst.smul_X _
  rw [sg, rescale_subst _ h1 h2, rescale_eq_subst, subst_comp_subst_apply h3 h1]
  congr 1; funext s
  rw [Pi.smul_apply', subst_smul h1, subst_X h1]
  exact (h s).trans (smul_eq_C_mul _ _).symm

omit [DecidableEq ι] in
include hS in
theorem sg_D1 (ε : ι → ℤˣ) (r : ι ⊕ ι) : sg ε (D r S) = C (ev ε r) * D r S := by
  have := D_rescale (ev ε) r S
  rw [show rescale (ev ε) S = S from hS.sg ε] at this
  conv_rhs => rw [this]
  exact (evC ε r _).symm
omit [DecidableEq ι] in
include hS in
theorem sg_D2 (ε : ι → ℤˣ) (r s : ι ⊕ ι) : sg ε (D s (D r S)) = C (ev ε s) * (C (ev ε r) * D s (D r S)) := by
  have := D_rescale (ev ε) s (D r S)
  rw [show rescale (ev ε) (D r S) = _ from sg_D1 hS ε r, ← smul_eq_C_mul, LinearMap.map_smul, smul_eq_C_mul] at this
  rw [this]
  exact (evC ε s _).symm

omit [DecidableEq ι] in
include hφ in
theorem sg_el (ε : ι → ℤˣ) (s : ι ⊕ ι) : sg ε (el φ (pl hl φ) s) = C (ev ε s) * el φ (pl hl φ) s := by
  rcases s with s | s
  · exact hφ.sg ε s
  · change sg ε (rot hl (φ s)) = _
    rw [sg_rot, hφ.sg, map_mul]
    refine congrArg₂ (· * ·) ?_ rfl
    rw [RingEquiv.eq_symm_apply .. |>.mp (rot_C hl _).symm]; rfl

theorem C_mul_subst {κ : Type*} {w : κ → Ser (ι ⊕ ι)} (hw : HasSubst w) (c : ℂ) (F : Ser κ) : subst w (C c * F) = C c * subst w F := by
  rw [subst_mul hw, subst_C]

theorem rot_symm_C_mul (c : ℂ) (F : Ser (ι ⊕ ι)) : (rot hl).symm (C c * F) = C c * (rot hl).symm F := by rw [map_mul, rot_C]

include h0 hS hφ in
theorem err_sg (ε : ι → ℤˣ) (i : ι) : sg ε (Err hl S φ i) = C (ev ε (Sum.inl i)) * Err hl S φ i := by
  have w0 : ∀ s, constantCoeff (el φ (pl hl φ) s) = 0 := by rintro (s | s); exacts [h0 s, pl0 hl φ h0 s]
  have hw := hs_el h0 (pl0 hl φ h0)
  have k : ∀ r, sg ε (subst (el φ (pl hl φ)) (D r S)) = C (ev ε r) * subst (el φ (pl hl φ)) (D r S) := fun r => by
    rw [sg_subst ε w0 (sg_el hl hφ ε), sg_D1 hS, C_mul_subst hw]
  rw [err_eq hl S φ h0, map_add, sg_rot_symm, k, k, rot_symm_C_mul, mul_add]; rfl

include h0 hS hφ in
theorem lop_sg (ε : ι → ℤˣ) (u : ι → Ser (ι ⊕ ι)) (i : ι) :
    Lop hl S φ (fun i => C (ev ε (Sum.inl i)) * sg ε (u i)) i = C (ev ε (Sum.inl i)) * sg ε (Lop hl S φ u i) := by
  have w0 : ∀ s, constantCoeff (el φ (pl hl φ) s) = 0 := by rintro (s | s); exacts [h0 s, pl0 hl φ h0 s]
  have hw := hs_el h0 (pl0 hl φ h0)
  set u' : ι → Ser (ι ⊕ ι) := fun i => C (ev ε (Sum.inl i)) * sg ε (u i)
  have e : ∀ s, el u' (pl hl u') s = C (ev ε s) * sg ε (el u (pl hl u) s) := by
    rintro (s | s)
    · rfl
    · change rot hl (C _ * sg ε (u s)) = C _ * sg ε (rot hl (u s))
      rw [map_mul, sg_rot, RingEquiv.eq_symm_apply .. |>.mp (rot_C hl _).symm]; rfl
  have k : ∀ r, sg ε (dT (el φ (pl hl φ)) (el u (pl hl u)) (D r S)) = C (ev ε r) * dT (el φ (pl hl φ)) (el u' (pl hl u')) (D r S) := fun r => by
    rw [dT, dT, map_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [map_mul, sg_subst ε w0 (sg_el hl hφ ε), sg_D2 hS, C_mul_subst hw, C_mul_subst hw, e]; ring
  have k' := evC ε
  rw [Lop, Lop, lin_eq hl S φ h0, lin_eq hl S φ h0, map_add, sg_rot_symm, k, k, rot_symm_C_mul, mul_add]
  exact congrArg₂ (· + ·) (k' (Sum.inr i) _).symm (k' (Sum.inl i) _).symm

omit [Fintype ι] [DecidableEq ι] in
theorem gen_sum {β κ R : Type*} [Fintype κ] [CommRing R] (A : Finset β) (c : R) (f : β → κ → R) (g : κ → R) :
    ∑ s, (c * ∑ b ∈ A, f b s) * g s = c * ∑ b ∈ A, ∑ s, f b s * g s := by
  rw [Finset.sum_comm, mul_sum]
  exact sum_congr rfl fun s _ => by rw [mul_assoc, sum_mul]

include h0 in
theorem lop_sum {β : Type*} (A : Finset β) (c : ℂ) (u : β → ι → Ser (ι ⊕ ι)) (i : ι) :
    Lop hl S φ (fun i => C c * ∑ b ∈ A, u b i) i = C c * ∑ b ∈ A, Lop hl S φ (u b) i := by
  have e : ∀ s, el (fun i => C c * ∑ b ∈ A, u b i) (pl hl fun i => C c * ∑ b ∈ A, u b i) s = C c * ∑ b ∈ A, el (u b) (pl hl (u b)) s := by
    rintro (s | s)
    · rfl
    · change rot hl (C c * ∑ b ∈ A, u b s) = _
      rw [map_mul, map_sum, RingEquiv.eq_symm_apply .. |>.mp (rot_C hl _).symm]; rfl
  have k : ∀ F : Ser (ι ⊕ ι), dT (el φ (pl hl φ)) (el (fun i => C c * ∑ b ∈ A, u b i) (pl hl fun i => C c * ∑ b ∈ A, u b i)) F =
      C c * ∑ b ∈ A, dT (el φ (pl hl φ)) (el (u b) (pl hl (u b))) F := fun F => by
    exact (sum_congr rfl fun s _ => by rw [e]).trans (gen_sum A (C c) (fun b s => el (u b) (pl hl (u b)) s) fun s => subst (el φ (pl hl φ)) (D s F))
  simp only [Lop, lin_eq hl S φ h0]
  rw [k, k, rot_symm_C_mul, map_sum, ← mul_add, ← sum_add_distrib]

/-- averaging does not increase a common bound -/
theorem nc_avg {α β : Type*} {P : (α →₀ ℕ) → ℝ≥0∞} (hP : IsW P) (A : Finset β) (hA : A.Nonempty) (F : β → Ser α) {b : ℝ≥0∞} (h : ∀ k ∈ A, nc P (F k) ≤ b) :
    nc P (C (((A.card : ℕ) : ℂ)⁻¹) * ∑ k ∈ A, F k) ≤ b := by
  have a0 : ((A.card : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have an : ‖((A.card : ℕ) : ℂ)‖ₑ = (A.card : ℝ≥0∞) := by rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
  refine (nc_mul hP _ _).trans ?_
  rw [nc_C hP, enorm_inv a0, an]
  calc _ ≤ (A.card : ℝ≥0∞)⁻¹ * (A.card * b) := by
        refine mul_le_mul' le_rfl ((nc_sum _ _).trans ((sum_le_sum h).trans_eq ?_)); rw [sum_const, nsmul_eq_mul]
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hA.card_pos.ne') (ENNReal.natCast_ne_top _), one_mul]

/-- one averaging step for a family of symmetries τ of the equation -/
theorem avg_step {β : Type*} (A : Finset β) (hA : A.Nonempty) (τ : β → (ι → Ser (ι ⊕ ι)) → ι → Ser (ι ⊕ ι)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h0 : ∀ i, constantCoeff (φ i) = 0) (hτ : ∀ k u i, Lop hl S φ (τ k u) i = τ k (Lop hl S φ u) i) (hE : ∀ k i, τ k (Err hl S φ) i = Err hl S φ i)
    (ha : ∀ k u v i, τ k (u + v) i = τ k u i + τ k v i) (hN : ∀ k u i, nc (Wb ρ) (τ k u i) = nc (Wb ρ) (u i))
    (u : ι → Ser (ι ⊕ ι)) {b q : ℝ≥0∞} (hu : ∀ i, nc (Wb ρ) (u i) ≤ b) (hq : ∀ i, nc (Wb ρ) (Err hl S φ i + Lop hl S φ u i) ≤ q) :
    (∀ i, nc (Wb ρ) (C (((A.card : ℕ) : ℂ)⁻¹) * ∑ k ∈ A, τ k u i) ≤ b) ∧
    ∀ i, nc (Wb ρ) (Err hl S φ i + Lop hl S φ (fun i => C (((A.card : ℕ) : ℂ)⁻¹) * ∑ k ∈ A, τ k u i) i) ≤ q := by
  have hP := isW_ball (ι := ι) hρ
  refine ⟨fun i => nc_avg hP A hA _ fun k _ => (hN k u i).le.trans (hu i), fun i => ?_⟩
  have a0 : ((A.card : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have : Err hl S φ i + Lop hl S φ (fun i => C (((A.card : ℕ) : ℂ)⁻¹) * ∑ k ∈ A, τ k u i) i =
      C (((A.card : ℕ) : ℂ)⁻¹) * ∑ k ∈ A, τ k (Err hl S φ + Lop hl S φ u) i := by
    rw [lop_sum hl h0]
    simp only [ha, hE, hτ, sum_add_distrib, sum_const, mul_add]
    congr 1
    rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast (C : ℂ →+* Ser (ι ⊕ ι)), ← map_mul, inv_mul_cancel₀ a0, map_one, one_mul]
  rw [this]
  exact nc_avg hP A hA _ fun k _ => (hN k _ i).le.trans (hq i)

omit [Fintype ι] [DecidableEq ι] in
theorem Eqn.avg {n : ℕ} {β : Type*} (A : Finset β) (c : ℂ) (F : β → Ser (ι ⊕ ι)) (h : ∀ k ∈ A, Eqn n (F k) 0) : Eqn n (C c * ∑ k ∈ A, F k) 0 := by
  have := (Eqn.refl _ (C c : Ser (ι ⊕ ι))).mul (Eqn.sum h)
  simpa only [sum_const_zero, mul_zero] using this
omit [Fintype ι] [DecidableEq ι] in
theorem Eqn.Cmul {n : ℕ} (c : ℂ) {F : Ser (ι ⊕ ι)} (h : Eqn n F 0) : Eqn n (C c * F) 0 := by
  have := (Eqn.refl n (C c : Ser (ι ⊕ ι))).mul h
  rwa [mul_zero] at this

include h0 hS hφ in
/-- **Symmetrization of an approximate solution.** -/
theorem symmetrize {ρ : ℝ} (hρ : 0 ≤ ρ) (u : ι → Ser (ι ⊕ ι)) {b q : ℝ≥0∞} (hu : ∀ i, nc (Wb ρ) (u i) ≤ b)
    (hq : ∀ i, nc (Wb ρ) (Err hl S φ i + Lop hl S φ u i) ≤ q) :
    ∃ v : ι → Ser (ι ⊕ ι), Sm v ∧ (∀ i, nc (Wb ρ) (v i) ≤ b) ∧ (∀ i, nc (Wb ρ) (Err hl S φ i + Lop hl S φ v i) ≤ q) ∧
      ∀ n, (∀ i, Eqn n (u i) 0) → ∀ i, Eqn n (v i) 0 := by
  classical
  obtain ⟨a1, a2⟩ := avg_step hl (univ : Finset (ι → ℤˣ)) univ_nonempty (fun ε u i => C (ev ε (Sum.inl i)) * sg ε (u i)) hρ h0
    (fun ε u i => lop_sg hl h0 hS hφ ε u i)
    (fun ε i => by rw [err_sg hl h0 hS hφ, evC])
    (fun ε u v i => by rw [Pi.add_apply, map_add, mul_add])
    (fun ε u i => by
      rw [← smul_eq_C_mul, nc]
      simp only [coeff_smul, enorm_mul, ← ofReal_norm (ev ε _), ev_norm, ENNReal.ofReal_one, one_mul]
      exact nc_rescale (ev_norm ε) _ _) u hu hq
  set u1 : ι → Ser (ι ⊕ ι) := fun i => C ((((univ : Finset (ι → ℤˣ)).card : ℕ) : ℂ)⁻¹) * ∑ ε : ι → ℤˣ, C (ev ε (Sum.inl i)) * sg ε (u i)
  have s1 : ∀ ε i, sg ε (u1 i) = C (ev ε (Sum.inl i)) * u1 i := fun ε i => by
    simp only [u1]
    rw [map_mul, sg_C, map_sum, mul_left_comm]; congr 1
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft ε) (fun ε' => sg ε (C (ev ε' (Sum.inl i)) * sg ε' (u i))) (fun ε' => C (ev ε (Sum.inl i)) * (C (ev ε' (Sum.inl i)) * sg ε' (u i))) fun ε' => ?_
    have m : ev (ε * ε') (Sum.inl i) = ev ε (Sum.inl i) * ev ε' (Sum.inl i) := by simp [ev]
    rw [map_mul, sg_C, sg_mul, Equiv.coe_mulLeft, m, CC, ← mul_assoc, ev_sq, one_mul]
  obtain ⟨b1, b2⟩ := avg_step hl (univ : Finset Bool) univ_nonempty (fun k u i => if k then sw (u i) else u i) hρ h0
    (fun k u i => by
      cases k
      · simp only [Bool.false_eq_true, ite_false]
      · simp only [ite_true]; exact lop_sw hl h0 hS hφ u i)
    (fun k i => by cases k <;> simp [err_sw hl h0 hS hφ])
    (fun k u v i => by cases k <;> simp)
    (fun k u i => by cases k <;> simp [nc_sw]) u1 a1 a2
  refine ⟨_, ⟨fun i => ?_, fun ε i => ?_⟩, b1, b2, fun n h i => Eqn.avg univ _ (fun k : Bool => if k then sw (u1 i) else u1 i) fun k _ => ?_⟩
  · rw [sw_mul, sw_C]; congr 1
    simp only [Fintype.univ_bool, sum_insert (show (true : Bool) ∉ ({false} : Finset Bool) by simp), sum_singleton, ite_true, Bool.false_eq_true, ite_false, map_add, sw_sw]
    rw [add_comm]
  · rw [map_mul, sg_C, mul_left_comm]; congr 1
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    cases k
    · simp only [Bool.false_eq_true, ite_false]; exact s1 ε i
    · simp only [ite_true]; rw [sg_sw, s1, sw_mul, sw_C]
  · have e0 : ∀ i, ∀ ε ∈ (univ : Finset (ι → ℤˣ)), Eqn n (C (ev ε (Sum.inl i)) * sg ε (u i)) 0 := fun i ε _ => ((h i).sg0 ε).Cmul _
    have e1 : ∀ i, Eqn n (u1 i) 0 := fun i => Eqn.avg _ _ _ (e0 i)
    cases k
    · simp only [Bool.false_eq_true, ite_false]; exact e1 i
    · simp only [ite_true]; exact (e1 i).sw0
end Treschev.N
#print axioms Treschev.N.symmetrize
