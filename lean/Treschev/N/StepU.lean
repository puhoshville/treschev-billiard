import Treschev.N.StepT
/-! # n dimensions: step (b) in a good state — the conjugacy correction and the quadratic error -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the generating function has the symmetries of the problem -/
theorem SmS_SF {F : Ser ι} (hF : Sqr F) : SmS (SF F) where
  sw := by
    have a : (fun s : ι ⊕ ι => (X s.swap : Ser (ι ⊕ ι))) = Sum.elim (fun i => X (Sum.inr i)) fun i => X (Sum.inl i) := by funext s; rcases s with s | s <;> rfl
    have b : (Sum.elim (fun i => X (Sum.inl i)) fun i => X (Sum.inr i) : ι ⊕ ι → Ser (ι ⊕ ι)) = X := by funext s; rcases s with s | s <;> rfl
    rw [sw_apply, a, SF_symm F (X0 _) (X0 _), b, subst_self]; rfl
  sg ε := by
    set y : ι → Ser (ι ⊕ ι) := fun i => X (Sum.inl i)
    set y' : ι → Ser (ι ⊕ ι) := fun i => X (Sum.inr i)
    have h1 : ∀ i, constantCoeff (y i) = 0 := X0 _
    have h2 : ∀ i, constantCoeff (y' i) = 0 := X0 _
    have k1 : ∀ i, constantCoeff (C (ev1 ε i) * y i) = 0 := fun i => by rw [map_mul, h1, mul_zero]
    have k2 : ∀ i, constantCoeff (C (ev1 ε i) * y' i) = 0 := fun i => by rw [map_mul, h2, mul_zero]
    have a : ev ε • (X : ι ⊕ ι → Ser (ι ⊕ ι)) = Sum.elim (fun i => C (ev1 ε i) * y i) fun i => C (ev1 ε i) * y' i := by
      funext s; rw [Pi.smul_apply', smul_eq_C_mul]; rcases s with s | s <;> rfl
    have g : GG (fun i => C (ev1 ε i) * y i) (fun i => C (ev1 ε i) * y' i) = GG y y' := by rw [GG, GG, gs_even ε h1, gs_even ε h2]
    have m : mm (fun i => C (ev1 ε i) * y i) (fun i => C (ev1 ε i) * y' i) = fun i => C (ev1 ε i) * mm y y' i := funext fun i => by rw [mm, mm, g]; ring
    rw [sg, rescale_eq_subst, a, SF_apply F k1 k2, g, m, scale_subst _ (mm_zero h1 h2), (sqr_iff F).mp hF]; rfl

omit [DecidableEq ι] in
theorem Ph_radius {κ : Type*} {ρ ρ' : ℝ} (h0 : 0 ≤ ρ') (h : ρ' ≤ ρ) (y : ℝ≥0∞) (H : Ser ((ι ⊕ ι) ⊕ κ)) : nc (Ph (Wb ρ') y) H ≤ nc (Ph (Wb ρ) y) H :=
  nc_mono (fun _ => mul_le_mul' (ENNReal.ofReal_le_ofReal (W_mono h0 h _)) le_rfl) H

section
variable [Nonempty ι] (p : Par ι)
noncomputable def iy (ι : Type*) [Fintype ι] (δ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (δ / Fintype.card ι)⁻¹
noncomputable def kF : ℝ≥0∞ := ‖p.F0‖ₑ + 1
/-- ‖V‖/ϵ, ‖u‖/ϵ, defect/ϵ², Taylor remainder/ϵ² -/
noncomputable def fV (δ : ℝ) : ℝ≥0∞ := sd p.g (1 - δ) p.T * (Fintype.card (ι ⊕ ι) * p.cW * (Fintype.card ι * p.z))
noncomputable def fu (δ : ℝ) : ℝ≥0∞ := Fintype.card (ι ⊕ ι) * p.z * fV p δ
noncomputable def fO (δ : ℝ) : ℝ≥0∞ :=
  (Fintype.card (ι ⊕ ι) : ℝ≥0∞) ^ 3 * p.cW ^ 2 * (sd p.g (1 - δ) p.T * (2 * (Fintype.card ι * p.z * iy ι δ)) * (Fintype.card ι * p.z))
noncomputable def fd' (δ : ℝ) : ℝ≥0∞ := Fintype.card (ι ⊕ ι) * iy ι δ * fV p δ + 2 * (Fintype.card (ι ⊕ ι) * (Fintype.card ι * p.H * p.z) * fO p δ)
noncomputable def fr (δ : ℝ) : ℝ≥0∞ := 2 * ((2 * yi p δ * fu p δ) ^ 2 * (yi p δ * (lf ι δ * kF p)))
noncomputable def f3 (δ : ℝ) : ℝ≥0∞ := fu p δ + 2 * yi p δ * fu p δ + (fd' p δ + fr p δ)

omit [Nonempty ι] [DecidableEq ι] in
theorem iy_big : Big (iy ι) := by
  refine ((Big.const (c := (Fintype.card ι : ℝ≥0∞)) (ENNReal.natCast_ne_top _)).mul Big.X).mono fun δ d0 _ => ?_
  rw [iy, inv_div, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
omit [Nonempty ι] in
theorem kF_fin : kF p ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨enorm_ne_top, ENNReal.one_ne_top⟩
theorem f3_big : Big (f3 p) := by
  have n1 := Big.const (ENNReal.natCast_ne_top (Fintype.card ι))
  have n2 := Big.const (ENNReal.natCast_ne_top (Fintype.card (ι ⊕ ι)))
  have t := Big.const (c := 2) ENNReal.ofNat_ne_top
  have z := Big.const p.z_fin
  have w := Big.const p.cW_fin
  have h := Big.const p.H_fin
  have k := Big.const (kF_fin p)
  have y := yi_big p
  have l := lf_big (ι := ι)
  have i := iy_big (ι := ι)
  have s : Big fun δ => sd p.g (1 - δ) p.T := by
    refine ((Big.const (c := ENNReal.ofReal (p.g * 2 ^ p.T)) ENNReal.ofReal_ne_top).mul (Big.X.pow p.T)).mono fun δ d0 _ => ?_
    rw [sd, sub_sub_cancel, div_eq_mul_inv, mul_pow, ← mul_assoc, ENNReal.ofReal_mul (by have := p.g0; positivity), ENNReal.ofReal_pow (inv_pos.mpr d0).le]
  have V : Big (fV p) := s.mul ((n2.mul w).mul (n1.mul z))
  have U : Big (fu p) := (n2.mul z).mul V
  have O : Big (fO p) := ((n2.pow 3).mul (w.pow 2)).mul ((s.mul (t.mul ((n1.mul z).mul i))).mul (n1.mul z))
  have d : Big (fd' p) := ((n2.mul i).mul V).add (t.mul ((n2.mul ((n1.mul h).mul z)).mul O))
  have r : Big (fr p) := t.mul ((((t.mul y).mul U).pow 2).mul (y.mul (l.mul k)))
  exact (U.add ((t.mul y).mul U)).add (d.add r)

variable {p}
/-- **Step (b).** A symmetric u of size C δ^{-C} ϵ makes the error C δ^{-C} ϵ². -/
theorem conj_good {ρ : ℝ} {a ϵ : ℝ≥0∞} {F : Ser ι} {φ : ι → Ser (ι ⊕ ι)} (G : Good p ρ a F φ) (ρ1 : ρ ≤ 1) (ha : a ≤ p.a0) {δ : ℝ} (d0 : 0 < δ) (dr : (3 + p.T) * δ < ρ)
    (hE : ∀ i, nc (Wb ρ) (Err p.lz (SF F) φ i) ≤ ϵ)
    (hav : ∀ (b : ι ⊕ ι) (t : ι →₀ ℕ), coeff (jk (t, t)) (∑ i, Err p.lz (SF F) φ i * EF b (φ i)) = 0) (hs : f3 p δ * ϵ ≤ 1) :
    ∃ u : ι → Ser (ι ⊕ ι), Sm u ∧ (∀ i, nc (Wb (ρ - (3 + p.T) * δ)) (u i) ≤ f3 p δ * ϵ) ∧
      (∀ n, (∀ i, Eqn n (Err p.lz (SF F) φ i) 0) → ∀ i, Eqn n (u i) 0) ∧
      ((∀ i, constantCoeff (u i) = 0) → ∀ i, nc (Wb (ρ - (3 + p.T) * δ)) (Err p.lz (SF F) (φ + u) i) ≤ f3 p δ * ϵ ^ 2) := by
  have T0 : (0 : ℝ) ≤ p.T := Nat.cast_nonneg _
  have T1 : 0 ≤ p.T * δ := by positivity
  have dr' : 3 * δ + p.T * δ < ρ := by rw [← add_mul]; exact dr
  obtain ⟨r1, r2, r3, r4, r5⟩ := rad ρ1 d0 (by linarith : 2 * δ < ρ)
  have hρ : 0 < ρ := by linarith
  have n1 := n_pos (ι := ι)
  obtain ⟨Y0, Yt⟩ := yi_ne (p := p) d0 r2
  set R := ρ - (3 + p.T) * δ with hR
  have R0 : 0 < R := by simp only [R]; linarith
  set ρ₁ := ρ - δ
  set r := ρ₁ * (1 - δ) ^ p.T
  have rR : R ≤ r := by
    have b := one_add_mul_le_pow (show (-2 : ℝ) ≤ -δ by linarith) p.T
    rw [← sub_eq_add_neg] at b
    have b' : 1 - p.T * δ ≤ (1 - δ) ^ p.T := by linarith
    calc R ≤ ρ₁ * (1 - p.T * δ) := by simp only [R, ρ₁]; nlinarith
      _ ≤ r := mul_le_mul_of_nonneg_left b' r3.le
  have r0 : 0 < r := R0.trans_le rR
  obtain ⟨hi, ih⟩ := G.hinv hρ ha
  obtain ⟨W, Wa, w1, w2, w3, w4, w5, w6⟩ := G.om hρ ha
  obtain ⟨u0, a1, a2, a3⟩ := lin_solve p.ln p.lz (SF F) φ G.h0 p.g0 p.hd (ρ := ρ) (ρ₁ := ρ₁) (θ := 1 - δ) (y := δ / Fintype.card ι) r3 (by positivity)
    (by rw [mul_div_cancel₀ _ (by linarith : (Fintype.card ι : ℝ) ≠ 0)]; simp only [ρ₁]; linarith) (by linarith) (by linarith) hE (G.z hρ ha) (G.H hρ ha) ih w1 w2 w3 w4 w5 w6 hav
  obtain ⟨u, s1, s2, s3, s4⟩ := symmetrize p.lz G.h0 (SmS_SF G.sq) G.sm (ρ := r) r0.le u0 a1 a3
  have ub : ∀ i, nc (Wb R) (u i) ≤ fu p δ * ϵ := fun i => (Wb_mono R0.le rR _).trans ((s2 i).trans (le_of_eq (by unfold fu fV bV; ring)))
  refine ⟨u, s1, fun i => (ub i).trans (mul_le_mul' (show fu p δ ≤ f3 p δ by unfold f3; exact le_add_right le_self_add) le_rfl), fun n hn => s4 n (a2 n hn), fun uz i => ?_⟩
  -- the Taylor remainder
  have lift := (Ph_radius R0.le (show R ≤ ρ - 2 * δ by simp only [R]; linarith) _ _).trans (G.lift ρ1 ha d0 (by linarith) F)
  have Fb : nc (Wn ρ) (subst (vv p.mz φ) F) ≤ kF p := nc_near G (isW_one hρ.le) G.nF le_rfl (p.a1 ha)
  have lift := lift.trans (mul_le_mul' le_rfl Fb)
  have x1 : 2 * yi p δ * (fu p δ * ϵ) ≤ 1 := by
    refine le_trans ?_ hs
    calc _ = (2 * yi p δ * fu p δ) * ϵ := by ring
      _ ≤ _ := mul_le_mul' (show 2 * yi p δ * fu p δ ≤ f3 p δ by unfold f3; exact le_add_right le_add_self) le_rfl
  have x2 : 2 * yi p δ * (fu p δ * ϵ) * ((yi p δ)⁻¹ / 2) = fu p δ * ϵ := by
    have y0 : yi p δ ≠ 0 := fun h => Yt (by rw [h, ENNReal.inv_zero])
    have yt : yi p δ ≠ ⊤ := fun h => Y0 (by rw [h, ENNReal.inv_top])
    calc _ = (2 * 2⁻¹) * (yi p δ * (yi p δ)⁻¹) * (fu p δ * ϵ) := by rw [div_eq_mul_inv]; ring
      _ = _ := by rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, ENNReal.mul_inv_cancel y0 yt, one_mul, one_mul]
  have tb := taylor_bound p.ln p.lz (SF F) φ G.h0 R0.le Y0 Yt lift u uz x1 (fun i => (ub i).trans x2.ge) i
  have df := (Wb_mono R0.le rR _).trans (s3 i)
  rw [inv_inv] at tb
  calc _ = nc (Wb R) ((Err p.lz (SF F) φ i + Lop p.lz (SF F) φ u i) + (Err p.lz (SF F) (φ + u) i - (Err p.lz (SF F) φ i + Lop p.lz (SF F) φ u i))) := by rw [add_sub_cancel]
    _ ≤ _ := (nc_add _ _).trans (add_le_add df tb)
    _ = (fd' p δ + fr p δ) * ϵ ^ 2 := by unfold fd' fr fO fV bV bO sd iy; ring
    _ ≤ _ := mul_le_mul' (show fd' p δ + fr p δ ≤ f3 p δ by unfold f3; exact le_add_self) le_rfl
end
end Treschev.N
#print axioms Treschev.N.conj_good
#print axioms Treschev.N.f3_big
