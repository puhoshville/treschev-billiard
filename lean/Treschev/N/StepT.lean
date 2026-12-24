import Treschev.N.LiftG
/-! # n dimensions: step (a) in a good state — the table correction, with bounds -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem Wn_mono {ρ ρ' : ℝ} (h0 : 0 ≤ ρ') (h : ρ' ≤ ρ) (F : Ser ι) : nc (Wn ρ') F ≤ nc (Wn ρ) F :=
  nc_mono (fun N => ENNReal.ofReal_le_ofReal (W_mono h0 h N)) F
/-- less radius, more tolerance -/
theorem Good.mono {p : Par ι} {ρ ρ' : ℝ} {a a' : ℝ≥0∞} {F : Ser ι} {φ : ι → Ser (ι ⊕ ι)} (G : Good p ρ a F φ) (h0 : 0 ≤ ρ') (h : ρ' ≤ ρ) (ha : a ≤ a') : Good p ρ' a' F φ :=
  { G with
    nφ := fun i => (Wb_mono h0 h _).trans ((G.nφ i).trans ha)
    nZ := fun i b => (Wb_mono h0 h _).trans ((G.nZ i b).trans ha)
    nV := fun i b => (Wn_mono h0 h _).trans ((G.nV i b).trans ha)
    nH := fun i b => (Wb_mono h0 h _).trans ((G.nH i b).trans ha)
    ns := by obtain ⟨ζ, e, h1, h2⟩ := G.ns; exact ⟨ζ, e, h1, (small_mono h0 h).trans (h2.trans ha)⟩
    nF := (Wn_mono h0 h _).trans (G.nF.trans ha) }

theorem Err_add {lam : ι → ℂ} (hl : ∀ i, lam i ≠ 0) {φ : ι → Ser (ι ⊕ ι)} (h0 : ∀ i, constantCoeff (φ i) = 0) (S S' : Ser (ι ⊕ ι)) (i : ι) :
    Err hl (S + S') φ i = Err hl S φ i + Err hl S' φ i := by
  rw [Err, Err, Err, map_add, map_add, subst_add (hs_el (mi0 hl φ h0) h0), subst_add (hs_el h0 (pl0 hl φ h0))]; abel
theorem hM_add {lam : ι → ℂ} (hl : ∀ i, lam i ≠ 0) {φ : ι → Ser (ι ⊕ ι)} (h0 : ∀ i, constantCoeff (φ i) = 0) (S S' : Ser (ι ⊕ ι)) (i j : ι) :
    hM hl (S + S') φ i j = hM hl S φ i j + hM hl S' φ i j := by
  rw [hM, hM, hM, map_add, map_add, subst_add (hs_el h0 (pl0 hl φ h0))]
theorem Err_bound {lam : ι → ℂ} (hn : ∀ i, ‖lam i‖ = 1) (hl : ∀ i, lam i ≠ 0) (S : Ser (ι ⊕ ι)) {φ : ι → Ser (ι ⊕ ι)} (h0 : ∀ i, constantCoeff (φ i) = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) {Y K : ℝ≥0∞} (Y0 : Y ≠ 0) (Yt : Y ≠ ⊤)
    (hS : nc (Ph (Wb ρ) Y) (hat (el φ (pl hl φ)) S) ≤ K) (i : ι) : nc (Wb ρ) (Err hl S φ i) ≤ 2 * (Y⁻¹ * K) := by
  have w0 : ∀ s, constantCoeff (el φ (pl hl φ) s) = 0 := by rintro (s | s); exacts [h0 s, pl0 hl φ h0 s]
  have r : ∀ s, nc (Wb ρ) (subst (el φ (pl hl φ)) (D s S)) ≤ Y⁻¹ * K := fun s => val_bound w0 (isW_ball hρ) (hat_D w0 (isW_ball hρ) hS Y0 Yt s)
  rw [err_eq hl S φ h0, two_mul]
  exact (nc_add _ _).trans (add_le_add ((nc_rot_symm hn hl _ _).le.trans (r _)) (r _))

section
variable [Nonempty ι] {p : Par ι}
theorem yi_ne {δ : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1) : (yi p δ)⁻¹ ≠ 0 ∧ (yi p δ)⁻¹ ≠ ⊤ := by
  have q0 := qr_pos p d0 d1
  rw [yi, inv_inv]
  exact ⟨mul_ne_zero (by simpa using q0) p.a0_pos, ENNReal.mul_ne_top ENNReal.ofReal_ne_top p.a0_fin⟩

omit [Nonempty ι] in
/-- G at the pair (φ,φ⁺) -/
theorem GG_shift {φ : ι → Ser (ι ⊕ ι)} (h0 : ∀ i, constantCoeff (φ i) = 0) : GG φ (pl p.lz φ) = rot p.mz (Gz p.mz φ) := by
  have a0 : ∀ s, constantCoeff ((lamv p.mu • (X : ι ⊕ ι → Ser (ι ⊕ ι))) s) = 0 := fun s => by
    rw [Pi.smul_apply', smul_eq_C_mul, map_mul, constantCoeff_X, mul_zero]
  have r : ∀ x : Ser (ι ⊕ ι), rot p.mz x = subst (lamv p.mu • (X : ι ⊕ ι → Ser (ι ⊕ ι))) x := fun x => by rw [rot_apply, rescale_eq_subst]
  rw [Gz, r, GG_map a0 (ym0 p.mz h0) (yp0 p.mz h0)]
  congr 1
  · funext i; rw [← r, ym, RingEquiv.apply_symm_apply]
  · funext i; rw [← r, yp, rot_twice]; rfl
omit [Nonempty ι] in
theorem coeff_rot_diag (F : Ser (ι ⊕ ι)) (t : ι →₀ ℕ) : coeff (jk (t, t)) (rot p.mz F) = coeff (jk (t, t)) F := by
  rw [← diag_rot p.mz (rot p.mz F), RingEquiv.symm_apply_apply]

/-- bound of the correction Q = ΔF∘v -/
noncomputable def f1 (p : Par ι) (δ : ℝ) : ℝ≥0∞ := 2 * (tl ι (1 - δ) * (Fintype.card ι * (Fintype.card ι * p.z)))
/-- bound of the increments caused by ΔF -/
noncomputable def f2 (p : Par ι) (δ : ℝ) : ℝ≥0∞ := (1 + 2 * (yi p δ * lf ι δ) + (2 * yi p δ) * (yi p δ * lf ι δ)) * f1 p δ + 1
omit [Nonempty ι] in
theorem f1_big : Big (f1 p) := by
  have h : Big fun δ => tl ι (1 - δ) := by
    refine ((Big.const (c := ENNReal.ofReal (8 ^ Fintype.card ι)) ENNReal.ofReal_ne_top).mul (Big.X.pow (Fintype.card ι))).mono fun δ d0 _ => ?_
    rw [tl, sub_sub_cancel, div_eq_mul_inv, mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (inv_pos.mpr d0).le]
  have n1 := ENNReal.natCast_ne_top (Fintype.card ι)
  exact (Big.const ENNReal.ofNat_ne_top).mul (h.mul (Big.const (ENNReal.mul_ne_top n1 (ENNReal.mul_ne_top n1 p.z_fin))))
theorem f2_big : Big (f2 p) := by
  have y := yi_big p
  have l := lf_big (ι := ι)
  have t := Big.const (c := 2) ENNReal.ofNat_ne_top
  have o := Big.const (c := 1) ENNReal.one_ne_top
  exact (((o.add (t.mul (y.mul l))).add ((t.mul y).mul (y.mul l))).mul f1_big).add o

/-- **Step (a).** ΔF makes the error orthogonal on average to all Euler fields; the state stays good. -/
theorem table_good {ρ : ℝ} {a ϵ : ℝ≥0∞} {F : Ser ι} {φ : ι → Ser (ι ⊕ ι)} (G : Good p ρ a F φ) (ρ1 : ρ ≤ 1) {δ : ℝ} (d0 : 0 < δ) (dr : 3 * δ < ρ)
    (hE : ∀ i, nc (Wb ρ) (Err p.lz (SF F) φ i) ≤ ϵ) (o3 : ∀ i, Eqn 3 (Err p.lz (SF F) φ i) 0) (hs : a + f2 p δ * ϵ ≤ p.a0) :
    ∃ F' : Ser ι, Good p (ρ - 3 * δ) (a + f2 p δ * ϵ) F' φ ∧ (∀ i, nc (Wb (ρ - 3 * δ)) (Err p.lz (SF F') φ i) ≤ f2 p δ * ϵ) ∧
      (∀ n, (∀ i, Eqn n (Err p.lz (SF F) φ i) 0) → Eqn (n + 1) F' F ∧ ∀ i, Eqn n (Err p.lz (SF F') φ i) 0) ∧
      (∀ (b : ι ⊕ ι) (t : ι →₀ ℕ), coeff (jk (t, t)) (∑ i, Err p.lz (SF F') φ i * EF b (φ i)) = 0) ∧ nc (Wn (ρ - 3 * δ)) (subst (vv p.mz φ) (F' - F)) ≤ f2 p δ * ϵ := by
  have ha : a ≤ p.a0 := le_self_add.trans hs
  obtain ⟨r1, r2, r3, r4, r5⟩ := rad ρ1 d0 (by linarith : 2 * δ < ρ)
  have hρ : 0 < ρ := by linarith
  have hP := isW_ball (ι := ι) hρ.le
  obtain ⟨ζ, e, h, sm, ad⟩ := G.adapted ha hρ
  obtain ⟨J, hJ, _⟩ := G.J hρ ha
  have hz := hasSubst_of_constantCoeff_zero h.z0
  have rθ : ρ - δ ≤ ρ * (1 - δ) := by nlinarith
  obtain ⟨f, fs, fb, fe, fo⟩ := table_step p.lz (SF F) G.h0 ad hρ.le ρ1 (θ := 1 - δ) (by linarith) (by linarith)
    (small_ok ha ((small_mono (by nlinarith) (by nlinarith)).trans sm)) hE (G.z hρ ha)
  -- Q = f/γ
  obtain ⟨s1, s2⟩ := p.rY ha ha
  have Gi : nc (Wb ρ) (Gz p.mz φ)⁻¹ ≤ 1 := GG_inv hP (ym0 p.mz G.h0) (yp0 p.mz G.h0) (r := a) (fun i => (nc_rot_symm p.mn p.mz _ _).le.trans (G.nφ i))
    (fun i => (nc_rot p.mn p.mz _ _).le.trans (G.nφ i)) (le_trans (by gcongr; exact le_self_add) s2)
  have G1 : Gz p.mz φ * (Gz p.mz φ)⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (by rw [Gz0 p.mz G.h0]; norm_num)
  have g1 : gam p.mz φ * fd (Gz p.mz φ)⁻¹ = 1 := by
    rw [gam, ← fd_mul, G1]; have := fd_C (ι := ι) 1; rwa [map_one, map_one] at this
  set Q := fd (Gz p.mz φ)⁻¹ * f
  have gQ : gam p.mz φ * Q = f := by simp only [Q]; rw [← mul_assoc, g1, one_mul]
  have ng : gam p.mz φ ≠ 0 := left_ne_zero_of_mul_eq_one g1
  have Qs : Sqr Q := (sqr_iff _).mpr fun ε => by
    refine mul_left_cancel₀ ng ?_
    have g2 : rescale (ev1 ε) (gam p.mz φ) = gam p.mz φ := by rw [gam, ← fd_sg, Gz_sg p.mz G.h0 G.sm]
    calc _ = rescale (ev1 ε) (gam p.mz φ * Q) := by rw [map_mul (rescale (ev1 ε)) (gam p.mz φ) Q, g2]
      _ = _ := by rw [gQ, (sqr_iff f).mp fs]
  have Qb : nc (Wn (ρ - δ)) Q ≤ f1 p δ * ϵ := by
    have P1 := isW_one (ι := ι) r3.le
    refine (nc_mul P1 _ _).trans ((mul_le_mul' ((nc_fd _ _).trans ((Wb_mono r3.le (by linarith) _).trans Gi)) ((Wn_mono r3.le rθ _).trans fb)).trans (le_of_eq ?_))
    rw [f1]; ring
  obtain ⟨ΔF, ΔS, ΔQ, Δo⟩ := sur_v p.mz G.h0 G.sm hJ Qs
  -- the averaged equation
  have key : ∀ t : ι →₀ ℕ, t ≠ 0 → coeff (jk (t, t)) (GG φ (pl p.lz φ) * subst (mm φ (pl p.lz φ)) ΔF) = -coeff (jk (t, t)) (subst (el φ (pl p.lz φ)) (SF F)) := fun t ht => by
    have rz : HasSubst fun i => rot p.mz (ζ i) := hasSubst_of_constantCoeff_zero fun i => (const_rescale _ _).trans (h.z0 i)
    have e1 : subst (mm φ (pl p.lz φ)) ΔF = rot p.mz (subst ζ Q) := by
      rw [show mm φ (pl p.lz φ) = fun l => subst (fun i => rot p.mz (ζ i)) (vv p.mz φ l) from funext fun l => mm_shift G h l,
        ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (vv0 p.mz G.h0)) rz, ΔQ]
      exact (rescale_subst _ hz rz Q).symm
    rw [e1, GG_shift G.h0, ← map_mul, coeff_rot_diag, ← h.he, mul_assoc, ← subst_mul hz, gQ]; exact fe t ht
  set F' := F + ΔF
  have ex := table_exact p.lz φ G.h0 F ΔF key
  -- bounds at radius ρ - 3δ
  have G2 := G.mono r3.le (by linarith : ρ - δ ≤ ρ) le_rfl
  have e3 : ρ - δ - 2 * δ = ρ - 3 * δ := by ring
  have l2 := G2.lift (by linarith) ha d0 (by linarith) ΔF
  rw [ΔQ, e3] at l2
  have l2' := l2.trans (mul_le_mul' le_rfl Qb)
  obtain ⟨Y0, Yt⟩ := yi_ne (p := p) d0 r2
  have R0 : 0 < ρ - 3 * δ := by linarith
  have b1 := Err_bound p.ln p.lz (SF ΔF) G.h0 R0.le Y0 Yt l2'
  have b2 := hM_bound p.lz (SF ΔF) φ G.h0 R0.le Y0 Yt l2'
  rw [inv_inv] at b1 b2
  have hy2 : ((yi p δ)⁻¹ / 2)⁻¹ = 2 * yi p δ := by
    rw [ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl two_ne_zero), div_eq_mul_inv, inv_inv]
  rw [hy2] at b2
  have c0 : f1 p δ * ϵ ≤ f2 p δ * ϵ := by
    refine mul_le_mul' ?_ le_rfl; unfold f2
    calc f1 p δ = 1 * f1 p δ := (one_mul _).symm
      _ ≤ _ := le_add_right (mul_le_mul' (le_add_right le_self_add) le_rfl)
  have c1 : ϵ + 2 * (yi p δ * (lf ι δ * (f1 p δ * ϵ))) ≤ f2 p δ * ϵ := by
    calc _ = (2 * (yi p δ * lf ι δ) * f1 p δ + 1) * ϵ := by ring
      _ ≤ _ := by unfold f2; gcongr; exact le_add_right le_add_self
  have c2 : 2 * yi p δ * (yi p δ * (lf ι δ * (f1 p δ * ϵ))) ≤ f2 p δ * ϵ := by
    calc _ = ((2 * yi p δ) * (yi p δ * lf ι δ) * f1 p δ) * ϵ := by ring
      _ ≤ _ := by unfold f2; gcongr; exact le_add_right (mul_le_mul' le_add_self le_rfl)
  have ΔO : ∀ n, (∀ i, Eqn n (Err p.lz (SF F) φ i) 0) → Eqn (n + 1) ΔF 0 := fun n hn => Δo _ (by
    have := (Eqn.refl (n + 1) (fd (Gz p.mz φ)⁻¹)).mul (fo n hn); rwa [mul_zero] at this)
  have SO : ∀ n, (∀ i, Eqn n (Err p.lz (SF F) φ i) 0) → Eqn (n + 1) (SF ΔF) 0 := fun n hn => by
    have := (ΔO n hn).SF
    rwa [show SF (0 : Ser ι) = 0 by rw [SF, subst_zero' (hasSubst_of_constantCoeff_zero (mm_zero (X0 _) (X0 _))), mul_zero]] at this
  have S3 := SO 3 o3
  refine ⟨F', ⟨G.h0, G.sm, ?_, G.cZ, G.cV, fun i j => ?_, ?_, fun i => ?_, fun i b => ?_, fun i j => ?_, fun i j => ?_, ⟨ζ, e, h, ?_⟩, ?_⟩, fun i => ?_, fun n hn => ⟨?_, fun i => ?_⟩, ex, by
    simp only [F']; rw [add_sub_cancel_left, ΔQ]; exact (Wn_mono R0.le (by linarith) _).trans (Qb.trans c0)⟩
  · exact fun N hN => by simp only [F']; rw [map_add, G.sq N hN, ΔS N hN, add_zero]
  · simp only [F']
    rw [SF_add, hM_add p.lz G.h0, map_add, G.cH, hM, const_subst (by rintro (s | s); exacts [G.h0 s, pl0 p.lz φ G.h0 s])]
    have := ((S3.D (Sum.inr j)).D (Sum.inl i)).const (n := 1)
    rw [map_zero, map_zero, map_zero] at this
    rw [this, add_zero]
  · simp only [F']; rw [map_add, G.cF, (ΔO 3 o3).const, map_zero, add_zero]
  · exact (Wb_mono R0.le (by linarith) _).trans ((G.nφ i).trans le_self_add)
  · exact (Wb_mono R0.le (by linarith) _).trans ((G.nZ i b).trans le_self_add)
  · exact (Wn_mono R0.le (by linarith) _).trans ((G.nV i j).trans le_self_add)
  · simp only [F']
    rw [SF_add, hM_add p.lz G.h0, add_sub_right_comm]
    exact (nc_add _ _).trans (add_le_add ((Wb_mono R0.le (by linarith) _).trans (G.nH i j)) ((b2 i j).trans c2))
  · exact (small_mono R0.le (by linarith)).trans (sm.trans le_self_add)
  · simp only [F']
    rw [subst_add (hasSubst_of_constantCoeff_zero (vv0 p.mz G.h0)), ΔQ, add_sub_right_comm]
    exact (nc_add _ _).trans (add_le_add ((Wn_mono R0.le (by linarith) _).trans G.nF) ((Wn_mono R0.le (by linarith) _).trans (Qb.trans c0)))
  · simp only [F']; rw [SF_add, Err_add p.lz G.h0]
    exact (nc_add _ _).trans ((add_le_add ((Wb_mono R0.le (by linarith) _).trans (hE i)) (b1 i)).trans c1)
  · have := (Eqn.refl (n + 1) F).add (ΔO n hn); rwa [add_zero] at this
  · simp only [F']; rw [SF_add, Err_add p.lz G.h0]
    have w1 := (Eqn.subst_right (a := el (mi p.lz φ) φ) (by rintro (s | s); exacts [mi0 p.lz φ G.h0 s, G.h0 s]) ((SO n hn).D (Sum.inr i)))
    have w2 := (Eqn.subst_right (a := el φ (pl p.lz φ)) (by rintro (s | s); exacts [G.h0 s, pl0 p.lz φ G.h0 s]) ((SO n hn).D (Sum.inl i)))
    rw [map_zero, subst_zero' (hs_el (mi0 p.lz φ G.h0) G.h0)] at w1
    rw [map_zero, subst_zero' (hs_el G.h0 (pl0 p.lz φ G.h0))] at w2
    have := (hn i).add (w1.add w2)
    simpa only [add_zero, Err] using this
end
end Treschev.N
#print axioms Treschev.N.table_good
#print axioms Treschev.N.f2_big
