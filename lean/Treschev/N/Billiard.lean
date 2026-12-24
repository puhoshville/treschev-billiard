import Treschev.N.Local
/-! # n dimensions: the generating function S(y,y') = (g+g') F((y+y')/(g+g')), g = √(1-|y|²) -/
open Finset MvPowerSeries
namespace Treschev.N
variable {ι : Type*} [Fintype ι]

/-- 1 - |y|² has a formal square root with constant term 1 -/
theorem exists_g : ∃ g : Ser ι, g ^ 2 = 1 - ∑ i, X i ^ 2 ∧ constantCoeff g = 1 := by
  set u : Ser ι := -∑ i, X i ^ 2
  have u0 : constantCoeff u = 0 := by simp [u]
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero u0
  set b : PowerSeries ℂ := PowerSeries.binomialSeries ℂ (1 / 2 : ℚ)
  have b2 : b ^ 2 = 1 + PowerSeries.X := by
    have := PowerSeries.binomialSeries_nat (R := ℚ) (A := ℂ) 1
    rw [pow_one] at this
    rw [sq, ← PowerSeries.binomialSeries_add, ← this]; norm_num
  refine ⟨PowerSeries.subst u b, ?_, ?_⟩
  · rw [← PowerSeries.subst_pow hu, b2, PowerSeries.subst_add hu, PowerSeries.subst_X hu, ← PowerSeries.coe_substAlgHom (R := ℂ) hu, map_one]
    simp only [u]; ring
  · have e : b = PowerSeries.C 1 + PowerSeries.X * PowerSeries.mk fun n => PowerSeries.coeff (n + 1) b := by
      have := PowerSeries.eq_X_mul_shift_add_const b
      rw [PowerSeries.binomialSeries_constantCoeff] at this
      rw [add_comm]; exact this
    rw [e, PowerSeries.subst_add hu, PowerSeries.subst_mul hu, PowerSeries.subst_X hu, map_add, map_mul, u0, zero_mul, add_zero, map_one,
      ← PowerSeries.coe_substAlgHom (R := ℂ) hu, map_one, map_one]

noncomputable def gs : Ser ι := (exists_g (ι := ι)).choose
theorem gs_sq : (gs : Ser ι) ^ 2 = 1 - ∑ i, X i ^ 2 := (exists_g (ι := ι)).choose_spec.1
theorem gs_zero : constantCoeff (gs : Ser ι) = 1 := (exists_g (ι := ι)).choose_spec.2

variable {α : Type*}
theorem const_subst {a : ι → Ser α} (h : ∀ i, constantCoeff (a i) = 0) (F : Ser ι) : constantCoeff (subst a F) = constantCoeff F := by
  have ha := hasSubst_of_constantCoeff_zero h
  have : constantCoeff (subst a (F - C (constantCoeff F))) = 0 := constantCoeff_subst_eq_zero ha h (by simp)
  rw [subst_sub ha, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at this
  exact this

/-- g(y) + g(y') -/
noncomputable def GG (y y' : ι → Ser α) : Ser α := subst y gs + subst y' gs
theorem GG_zero {y y' : ι → Ser α} (h : ∀ i, constantCoeff (y i) = 0) (h' : ∀ i, constantCoeff (y' i) = 0) : constantCoeff (GG y y') = 2 := by
  rw [GG, map_add, const_subst h, const_subst h', gs_zero]; norm_num
/-- (y+y')/(g(y)+g(y')) -/
noncomputable def mm (y y' : ι → Ser α) (i : ι) : Ser α := (y i + y' i) * (GG y y')⁻¹
omit [Fintype ι] in
theorem mm_zero [Fintype ι] {y y' : ι → Ser α} (h : ∀ i, constantCoeff (y i) = 0) (h' : ∀ i, constantCoeff (y' i) = 0) (i) :
    constantCoeff (mm y y' i) = 0 := by rw [mm, map_mul, map_add, h, h', add_zero, zero_mul]

/-- **The generating function of the billiard** in the variables y = X (inl), y' = X (inr) -/
noncomputable def SF (F : Ser ι) : Ser (ι ⊕ ι) :=
  GG (fun i => X (Sum.inl i)) (fun i => X (Sum.inr i)) * subst (mm (fun i => X (Sum.inl i)) fun i => X (Sum.inr i)) F

theorem X0 {β : Type*} (f : ι → β) (i : ι) : constantCoeff (X (f i) : Ser β) = 0 := constantCoeff_X _
/-- S is linear in F -/
theorem SF_add (F F' : Ser ι) : SF (F + F') = SF F + SF F' := by
  rw [SF, subst_add (hasSubst_of_constantCoeff_zero (mm_zero (X0 _) (X0 _))), mul_add]; rfl

/-- S(y,y') for series y, y' -/
theorem SF_apply (F : Ser ι) {y y' : ι → Ser α} (h : ∀ i, constantCoeff (y i) = 0) (h' : ∀ i, constantCoeff (y' i) = 0) :
    subst (Sum.elim y y') (SF F) = GG y y' * subst (mm y y') F := by
  have hs : HasSubst (Sum.elim y y') := hasSubst_of_constantCoeff_zero (by rintro (i | i); exacts [h i, h' i])
  set yl : ι → Ser (ι ⊕ ι) := fun i => X (Sum.inl i)
  set yr : ι → Ser (ι ⊕ ι) := fun i => X (Sum.inr i)
  have l0 : ∀ i, constantCoeff (yl i) = 0 := X0 _
  have r0 : ∀ i, constantCoeff (yr i) = 0 := X0 _
  have el1 : ∀ i, subst (Sum.elim y y') (yl i) = y i := fun i => by rw [subst_X hs]; rfl
  have er1 : ∀ i, subst (Sum.elim y y') (yr i) = y' i := fun i => by rw [subst_X hs]; rfl
  have G : subst (Sum.elim y y') (GG yl yr) = GG y y' := by
    rw [GG, subst_add hs, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero l0) hs, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero r0) hs]
    simp only [el1, er1]; rfl
  have G1 : GG yl yr * (GG yl yr)⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (by rw [GG_zero l0 r0]; norm_num)
  have G2 : GG y y' * (GG y y')⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (by rw [GG_zero h h']; norm_num)
  have I : subst (Sum.elim y y') (GG yl yr)⁻¹ = (GG y y')⁻¹ := by
    have := congrArg (subst (Sum.elim y y')) G1
    rw [subst_mul hs, G, subst_one' hs] at this
    calc _ = (GG y y' * (GG y y')⁻¹) * subst (Sum.elim y y') (GG yl yr)⁻¹ := by rw [G2, one_mul]
      _ = (GG y y' * subst (Sum.elim y y') (GG yl yr)⁻¹) * (GG y y')⁻¹ := by ring
      _ = _ := by rw [this, one_mul]
  have M : (fun i => subst (Sum.elim y y') (mm yl yr i)) = mm y y' := funext fun i => by
    rw [mm, subst_mul hs, subst_add hs, el1, er1, I]; rfl
  rw [SF, subst_mul hs, G, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (mm_zero l0 r0)) hs, M]

/-- S(y,y') = S(y',y) -/
theorem SF_symm (F : Ser ι) {y y' : ι → Ser α} (h : ∀ i, constantCoeff (y i) = 0) (h' : ∀ i, constantCoeff (y' i) = 0) :
    subst (Sum.elim y y') (SF F) = subst (Sum.elim y' y) (SF F) := by
  have a : GG y y' = GG y' y := add_comm _ _
  have b : mm y y' = mm y' y := funext fun i => by rw [mm, mm, a, add_comm]
  rw [SF_apply F h h', SF_apply F h' h, a, b]
end Treschev.N
#print axioms Treschev.N.SF_apply
#print axioms Treschev.N.SF_symm
