import Treschev.N.Local
import Treschev.N.NewtonAlg
import Treschev.N.Torus
/-! # n dimensions: the Euler–Lagrange error of a formal generating function S(y,y')

The matrices h, B, Z of `NewtonAlg` are here the actual second derivatives of S along φ⁻, φ, φ⁺ and the Jacobian of φ. -/
open Finset MvPowerSeries
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The rotation -/
/-- multipliers of the variables: λ for z, λ⁻¹ for w -/
noncomputable def lamv (lam : ι → ℂ) : ι ⊕ ι → ℂ := Sum.elim lam fun i => (lam i)⁻¹
omit [Fintype ι] [DecidableEq ι] in
theorem lamv_ne {lam : ι → ℂ} (h : ∀ i, lam i ≠ 0) (a) : lamv lam a ≠ 0 := by
  rcases a with a | a
  · exact h a
  · exact inv_ne_zero (h a)

noncomputable def rot {lam : ι → ℂ} (h : ∀ i, lam i ≠ 0) : Ser (ι ⊕ ι) ≃+* Ser (ι ⊕ ι) :=
  RingEquiv.ofRingHom (rescale (lamv lam)) (rescale (lamv lam)⁻¹)
    (RingHom.ext fun F => by
      rw [RingHom.comp_apply, rescale_rescale, show (lamv lam)⁻¹ * lamv lam = 1 from funext fun a => inv_mul_cancel₀ (lamv_ne h a), rescale_one])
    (RingHom.ext fun F => by
      rw [RingHom.comp_apply, rescale_rescale, show lamv lam * (lamv lam)⁻¹ = 1 from funext fun a => mul_inv_cancel₀ (lamv_ne h a), rescale_one])

section
variable {lam : ι → ℂ} (hl : ∀ i, lam i ≠ 0)
omit [Fintype ι] [DecidableEq ι]
theorem rot_apply (F) : rot hl F = rescale (lamv lam) F := rfl
theorem rot_symm (F) : (rot hl).symm F = rescale (lamv lam)⁻¹ F := rfl
theorem rot_C (c : ℂ) : (rot hl).symm (C c) = C c := by
  classical
  ext x; rw [rot_symm, coeff_rescale, coeff_C]; split_ifs with h
  · subst h; simp
  · simp

theorem D_rescale {α : Type*} (v : α → ℂ) (a : α) (F : Ser α) : D a (rescale v F) = C (v a) * rescale v (D a F) := by
  classical
  ext x
  rw [coeff_D, coeff_rescale, coeff_C_mul, coeff_rescale, coeff_D,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), Finsupp.prod_single_index (h := fun s m => v s ^ m) (pow_zero _), pow_one]
  ring
theorem const_rescale {α : Type*} (v : α → ℂ) (F : Ser α) : constantCoeff (rescale v F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]; simp
theorem rescale_subst {α β : Type*} (v : α → ℂ) {a : β → Ser α} (ha : HasSubst a) (ha' : HasSubst fun s => rescale v (a s)) (F : Ser β) :
    rescale v (subst a F) = subst (fun s => rescale v (a s)) F := by
  have hv : HasSubst (v • (X : α → Ser α)) := HasSubst.smul_X v
  simp only [rescale_eq_subst] at ha' ⊢
  rw [subst_comp_subst_apply ha hv]
end

/-- the pair (y,y') as an argument of S -/
def el {α : Type*} (y y' : ι → Ser α) : ι ⊕ ι → Ser α := Sum.elim y y'
omit [DecidableEq ι] in
theorem hs_el {α : Type*} {y y' : ι → Ser α} (h : ∀ i, constantCoeff (y i) = 0) (h' : ∀ i, constantCoeff (y' i) = 0) : HasSubst (el y y') :=
  hasSubst_of_constantCoeff_zero (by rintro (i | i); exacts [h i, h' i])

section
variable {lam : ι → ℂ} (hl : ∀ i, lam i ≠ 0) (S : Ser (ι ⊕ ι)) (φ : ι → Ser (ι ⊕ ι))
/-- φ⁺ -/
noncomputable def pl (i : ι) : Ser (ι ⊕ ι) := rot hl (φ i)
/-- φ⁻ -/
noncomputable def mi (i : ι) : Ser (ι ⊕ ι) := (rot hl).symm (φ i)

/-- **The Euler–Lagrange error** ∂₂S(φ⁻,φ) + ∂₁S(φ,φ⁺) -/
noncomputable def Err (i : ι) : Ser (ι ⊕ ι) := subst (el (mi hl φ) φ) (D (Sum.inr i) S) + subst (el φ (pl hl φ)) (D (Sum.inl i) S)
/-- ∂₁∂₂S(φ,φ⁺) -/
noncomputable def hM : Matrix ι ι (Ser (ι ⊕ ι)) := fun i j => subst (el φ (pl hl φ)) (D (Sum.inl i) (D (Sum.inr j) S))
/-- ∂₂∂₂S(φ⁻,φ) + ∂₁∂₁S(φ,φ⁺) -/
noncomputable def BM : Matrix ι ι (Ser (ι ⊕ ι)) := fun i j =>
  subst (el (mi hl φ) φ) (D (Sum.inr i) (D (Sum.inr j) S)) + subst (el φ (pl hl φ)) (D (Sum.inl i) (D (Sum.inl j) S))
/-- the Jacobian of φ -/
noncomputable def ZM : Matrix ι (ι ⊕ ι) (Ser (ι ⊕ ι)) := fun i a => D a (φ i)
noncomputable def LM (lam : ι → ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) (Ser (ι ⊕ ι)) := Matrix.diagonal fun a => C (lamv lam a)
noncomputable def LiM (lam : ι → ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) (Ser (ι ⊕ ι)) := Matrix.diagonal fun a => C (lamv lam a)⁻¹
omit [Fintype ι] in
theorem BM_symm : (BM hl S φ).transpose = BM hl S φ := by
  ext i j : 2; simp only [Matrix.transpose_apply, BM]; rw [D_comm (Sum.inr j), D_comm (Sum.inl j)]
include hl in
theorem LM_mul : LM lam * LiM lam = 1 := by
  rw [LM, LiM, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext a
  rw [← map_mul, mul_inv_cancel₀ (lamv_ne hl a), map_one]
include hl in
theorem LiM_mul : LiM lam * LM lam = 1 := by
  rw [LM, LiM, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext a
  rw [← map_mul, inv_mul_cancel₀ (lamv_ne hl a), map_one]
theorem LiM_tr : (LiM lam).transpose = LiM lam := Matrix.diagonal_transpose _
omit [Fintype ι] in
theorem dn_LM : dn (rot hl) (LM lam) = LM lam := by
  rw [dn, LM, Matrix.diagonal_map (map_zero _)]; congr 1; funext a; exact rot_C hl _
omit [Fintype ι] in
theorem dn_LiM : dn (rot hl) (LiM lam) = LiM lam := by
  rw [dn, LiM, Matrix.diagonal_map (map_zero _)]; congr 1; funext a; exact rot_C hl _

variable (h0 : ∀ i, constantCoeff (φ i) = 0)
include h0
omit [Fintype ι] [DecidableEq ι] in
theorem pl0 (i) : constantCoeff (pl hl φ i) = 0 := by rw [pl, rot_apply, const_rescale, h0]
omit [Fintype ι] [DecidableEq ι] in
theorem mi0 (i) : constantCoeff (mi hl φ i) = 0 := by rw [mi, rot_symm, const_rescale, h0]

omit [DecidableEq ι] in
/-- shifting S(φ,φ⁺) back gives S(φ⁻,φ) -/
theorem rot_back (F : Ser (ι ⊕ ι)) : (rot hl).symm (subst (el φ (pl hl φ)) F) = subst (el (mi hl φ) φ) F := by
  have e : (fun s => rescale (lamv lam)⁻¹ (el φ (pl hl φ) s)) = el (mi hl φ) φ := by
    funext s; rcases s with i | i
    · rfl
    · exact (rot hl).symm_apply_apply (φ i)
  rw [rot_symm, rescale_subst _ (hs_el h0 (pl0 hl φ h0)) (by rw [e]; exact hs_el (mi0 hl φ h0) h0), e]

omit [Fintype ι] [DecidableEq ι] h0 in
theorem D_pl (a : ι ⊕ ι) (i) : D a (pl hl φ i) = C (lamv lam a) * rot hl (D a (φ i)) := by
  rw [pl, rot_apply, D_rescale]; rfl
omit [Fintype ι] [DecidableEq ι] h0 in
theorem D_mi (a : ι ⊕ ι) (i) : D a (mi hl φ i) = C (lamv lam a)⁻¹ * (rot hl).symm (D a (φ i)) := by
  rw [mi, rot_symm, D_rescale]; rfl

omit [Fintype ι] [DecidableEq ι] h0 in
theorem four {a b c d a' b' c' d' : Ser (ι ⊕ ι)} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    a + (b + c) + d = a' + b' + (c' + d') := by rw [h1, h2, h3, h4, add_assoc a', add_assoc b', add_assoc a']

theorem lin_apply {c : Type*} (u : Matrix ι c (Ser (ι ⊕ ι))) (i : ι) (k : c) : Lin (rot hl) (hM hl S φ) (BM hl S φ) u i k =
    ∑ s, el (fun j => (rot hl).symm (u j k)) (fun j => u j k) s * subst (el (mi hl φ) φ) (D s (D (Sum.inr i) S)) +
    ∑ s, el (fun j => u j k) (fun j => rot hl (u j k)) s * subst (el φ (pl hl φ)) (D s (D (Sum.inl i) S)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Lin, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, dn, up, Matrix.map_apply, hM, BM, rot_back hl φ h0,
    el, Sum.elim_inl, Sum.elim_inr, add_mul, sum_add_distrib]
  refine four (sum_congr rfl fun j _ => (mul_comm _ _).trans (congrArg _ (rot_back hl φ h0 _))) (sum_congr rfl fun j _ => ?_) (sum_congr rfl fun j _ => ?_) (sum_congr rfl fun j _ => ?_)
  · rw [D_comm (Sum.inr i), mul_comm]
  · rw [D_comm (Sum.inl i), mul_comm]
  · rw [D_comm (Sum.inl i), mul_comm]

/-- the error as a column and its Jacobian -/
noncomputable def EM : Matrix ι Unit (Ser (ι ⊕ ι)) := fun i _ => Err hl S φ i
noncomputable def DEM : Matrix ι (ι ⊕ ι) (Ser (ι ⊕ ι)) := fun i a => D a (Err hl S φ i)

/-- **The Jacobian of the error is the abstract expression `Der`**: the whole algebra of the Newton step applies. -/
theorem err_deriv : DEM hl S φ = Der (rot hl) (hM hl S φ) (BM hl S φ) (ZM φ) (LM lam) (LiM lam) := by
  refine Matrix.ext fun i a => ?_
  rw [DEM, Err, map_add, chain (hs_el (mi0 hl φ h0) h0), chain (hs_el h0 (pl0 hl φ h0)), Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Der, LM, LiM, Matrix.add_apply, Matrix.mul_apply (M := Matrix.transpose _), Matrix.mul_apply (M := hM hl S φ), Matrix.mul_apply (M := BM hl S φ),
    Matrix.mul_diagonal, Matrix.transpose_apply, dn, up, Matrix.map_apply, hM, BM, ZM, rot_back hl φ h0,
    el, Sum.elim_inl, Sum.elim_inr, add_mul, sum_add_distrib]
  refine (four (sum_congr rfl fun j _ => ?_) (sum_congr rfl fun j _ => ?_) (sum_congr rfl fun j _ => ?_) (sum_congr rfl fun j _ => ?_)).symm
  · rw [D_mi, mul_comm, mul_comm (C _)]
    exact congrArg _ (rot_back hl φ h0 _)
  · rw [D_comm (Sum.inr i), mul_comm]
  · rw [D_comm (Sum.inl i), mul_comm]
  · rw [D_pl, D_comm (Sum.inl i), mul_comm, mul_comm (C _)]

/-- The form is invariant up to the Jacobian of the error. -/
theorem form_invariant :
    om (rot hl) (hM hl S φ) (ZM φ) (LM lam) - (LiM lam).transpose * dn (rot hl) (om (rot hl) (hM hl S φ) (ZM φ) (LM lam)) * LiM lam =
      (ZM φ).transpose * DEM hl S φ - (DEM hl S φ).transpose * ZM φ := by
  rw [err_deriv hl S φ h0]
  exact om_invariant (rot hl) _ _ _ _ _ (BM_symm hl S φ) (LM_mul hl) (dn_LM hl) LiM_tr

/-- **The Newton step for a concrete S.** If h and the form are invertible and V solves V⁺ = ΛV + t - o with
t = -ΛWZᵀE, then u = ZV solves the linearized equation up to DE·V and the contribution of the obstruction o. -/
theorem newton_concrete {hi : Matrix ι ι (Ser (ι ⊕ ι))} {W : Matrix (ι ⊕ ι) (ι ⊕ ι) (Ser (ι ⊕ ι))}
    (ih : hi * hM hl S φ = 1) (Wl : W * om (rot hl) (hM hl S φ) (ZM φ) (LM lam) = 1) (Wr : om (rot hl) (hM hl S φ) (ZM φ) (LM lam) * W = 1)
    (V o : Matrix (ι ⊕ ι) Unit (Ser (ι ⊕ ι)))
    (hV : up (rot hl) V = LM lam * V + -(LM lam * (W * ((ZM φ).transpose * EM hl S φ))) - o) :
    Lin (rot hl) (hM hl S φ) (BM hl S φ) (ZM φ * V) = -EM hl S φ + DEM hl S φ * V +
      ((dn (rot hl) (hM hl S φ)).transpose * dn (rot hl) (ZM φ * LiM lam * o) - hM hl S φ * up (rot hl) (ZM φ) * o) := by
  obtain ⟨a, b⟩ := t_eq (rot hl) (Equiv.refl _) (hM hl S φ) hi (ZM φ) (LM lam) (LiM lam) W (LiM_mul hl) (LM_mul hl) ih Wl Wr (EM hl S φ)
  rw [err_deriv hl S φ h0]
  exact newton_step (rot hl) _ _ _ _ _ (LiM_mul hl) (dn_LiM hl) V _ o _ hV a b
end

/-! ### The averaged identities -/
/-- the Euler field x_a ∂/∂x_a -/
noncomputable def EF {α : Type*} (a : α) (F : Ser α) : Ser α := X a * D a F
theorem coeff_EF {α : Type*} (a : α) (F : Ser α) (x : α →₀ ℕ) : coeff x (EF a F) = (x a : ℂ) * coeff x F := by
  classical
  rw [EF, X, coeff_monomial_mul]
  split_ifs with h
  · rw [coeff_D, tsub_add_cancel_of_le h, one_mul, mul_comm]
    congr 1
    have : 1 ≤ x a := Finsupp.single_le_iff.mp h
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; push_cast [this]; ring
  · have : x a = 0 := by by_contra hc; exact h (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hc))
    rw [this]; simp

section
variable {lam : ι → ℂ} (hl : ∀ i, lam i ≠ 0) (S : Ser (ι ⊕ ι)) (φ : ι → Ser (ι ⊕ ι))
omit [Fintype ι] [DecidableEq ι] in
theorem EF_rot (a : ι ⊕ ι) (F : Ser (ι ⊕ ι)) : (rot hl).symm (EF a (rot hl F)) = EF a F := by
  ext x; rw [rot_symm, coeff_rescale, coeff_EF, rot_apply, coeff_rescale, coeff_EF]
  have : (x.prod fun s m => (lamv lam)⁻¹ s ^ m) * (x.prod fun s m => lamv lam s ^ m) = 1 := by
    rw [Finsupp.prod, Finsupp.prod, ← prod_mul_distrib]
    exact prod_eq_one fun s _ => by rw [← mul_pow, Pi.inv_apply, inv_mul_cancel₀ (lamv_ne hl s), one_pow]
  linear_combination (x a * coeff x F : ℂ) * this
omit [DecidableEq ι] in
/-- rotations do not change resonant coefficients -/
theorem diag_rot (F : Ser (ι ⊕ ι)) (t : ι →₀ ℕ) : coeff (jk (t, t)) ((rot hl).symm F) = coeff (jk (t, t)) F := by
  rw [rot_symm, coeff_rescale, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type, ← prod_mul_distrib]
  rw [prod_eq_one fun i _ => ?_, one_mul]
  have := hl i
  simp only [jk, Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr, Pi.inv_apply, lamv, Sum.elim_inl, Sum.elim_inr]
  rw [← mul_pow, inv_inv, inv_mul_cancel₀ this, one_pow]

omit [DecidableEq ι] in
/-- **Noether identity**: ⟨∑ E_i x_a∂_a φ_i⟩ = c_l ∂⟨S(φ,φ⁺)⟩/∂c_l for a = z_l or w_l. -/
theorem noether (h0 : ∀ i, constantCoeff (φ i) = 0) (a : ι ⊕ ι) (t : ι →₀ ℕ) :
    coeff (jk (t, t)) (∑ i, Err hl S φ i * EF a (φ i)) = (jk (t, t) a : ℂ) * coeff (jk (t, t)) (subst (el φ (pl hl φ)) S) := by
  rw [← coeff_EF, EF, chain (hs_el h0 (pl0 hl φ h0)), Fintype.sum_sum_type, mul_add, map_add]
  have second : coeff (jk (t, t)) (X a * ∑ i, D a (el φ (pl hl φ) (Sum.inr i)) * subst (el φ (pl hl φ)) (D (Sum.inr i) S)) =
      coeff (jk (t, t)) (∑ i, subst (el (mi hl φ) φ) (D (Sum.inr i) S) * EF a (φ i)) := by
    rw [← diag_rot hl]
    congr 1
    rw [mul_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, map_mul, rot_back hl φ h0, mul_comm]
    congr 1; exact EF_rot hl a (φ i)
  rw [second, ← map_add]
  congr 1
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Err, el, Sum.elim_inl, EF]; ring
end
end Treschev.N
#print axioms Treschev.N.newton_concrete
#print axioms Treschev.N.form_invariant
#print axioms Treschev.N.noether
