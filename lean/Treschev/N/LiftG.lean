import Treschev.N.State
/-! # n dimensions: the bound for S(φ+t, φ⁺+t') in a good state -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the product of the constants in the smallness condition for the implicit function -/
noncomputable def LM' (p : Par ι) (δ : ℝ) : ℝ := 8 * Fintype.card ι * (p.cJ.toReal + 1) * ((δ⁻¹) ^ (2 * Fintype.card ι)) ^ 2 * 2 ^ Fintype.card ι
/-- the radius in t, relative to a₀ -/
noncomputable def qr (p : Par ι) (δ : ℝ) : ℝ := (δ / Fintype.card ι / LM' p δ) * (δ / Fintype.card ι) / LM' p δ
/-- the inverse radius in t -/
noncomputable def yi (p : Par ι) (δ : ℝ) : ℝ≥0∞ := (ENNReal.ofReal (qr p δ) * p.a0)⁻¹
/-- the bound of S -/
noncomputable def lf (ι : Type*) [Fintype ι] (δ : ℝ) : ℝ≥0∞ := 3 * (ENNReal.ofReal ((δ⁻¹) ^ (2 * Fintype.card ι)) * ENNReal.ofReal (2 ^ Fintype.card ι))

theorem n_pos [Nonempty ι] : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
theorem LM_ge [Nonempty ι] (p : Par ι) {δ : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1) : 8 ≤ LM' p δ := by
  have n1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have c1 : 1 ≤ p.cJ.toReal + 1 := by have := ENNReal.toReal_nonneg (a := p.cJ); linarith
  have x1 : 1 ≤ ((δ⁻¹) ^ (2 * Fintype.card ι)) ^ 2 := one_le_pow₀ (one_le_pow₀ ((one_le_inv₀ d0).mpr d1))
  have t1 : (1 : ℝ) ≤ 2 ^ Fintype.card ι := one_le_pow₀ (by norm_num)
  calc (8 : ℝ) = 8 * 1 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := by unfold LM'; gcongr
theorem qr_pos [Nonempty ι] (p : Par ι) {δ : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1) : 0 < qr p δ := by
  have := LM_ge p d0 d1
  have n1 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  unfold qr; positivity
theorem lf_big : Big (lf ι) := by
  refine (Big.const (c := 3 * ENNReal.ofReal (2 ^ Fintype.card ι)) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)).mul (Big.X.pow (2 * Fintype.card ι)) |>.mono fun δ d0 _ => ?_
  rw [lf, ENNReal.ofReal_pow (inv_pos.mpr d0).le]; exact le_of_eq (by ring)
theorem yi_big [Nonempty ι] (p : Par ι) : Big (yi p) := by
  have n1 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set c := (8 * Fintype.card ι * (p.cJ.toReal + 1) * 2 ^ Fintype.card ι : ℝ)
  have c0 : 0 ≤ c := by have := ENNReal.toReal_nonneg (a := p.cJ); positivity
  refine ((Big.const (c := ENNReal.ofReal ((Fintype.card ι : ℝ) ^ 2 * c ^ 2) * p.th) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top p.th_fin)).mul (Big.X.pow (8 * Fintype.card ι + 2))).mono fun δ d0 d1 => ?_
  have l8 := LM_ge p d0 d1
  have q0 := qr_pos p d0 d1
  have x0 : 0 < δ⁻¹ := inv_pos.mpr d0
  rw [yi, ENNReal.mul_inv (Or.inl (by simpa using q0)) (Or.inl ENNReal.ofReal_ne_top), Par.a0, inv_inv, ← ENNReal.ofReal_inv_of_pos q0, ← ENNReal.ofReal_pow x0.le]
  have e : (qr p δ)⁻¹ = (Fintype.card ι : ℝ) ^ 2 * c ^ 2 * δ⁻¹ ^ (8 * Fintype.card ι + 2) := by
    have : LM' p δ = c * ((δ⁻¹) ^ (2 * Fintype.card ι)) ^ 2 := by unfold LM'; ring
    have h : (qr p δ)⁻¹ = (Fintype.card ι : ℝ) ^ 2 * (LM' p δ) ^ 2 * δ⁻¹ ^ 2 := by unfold qr; field_simp
    rw [h, this]; ring
  rw [e, ENNReal.ofReal_mul (by positivity)]; exact le_of_eq (by ring)

section
variable [Nonempty ι] {p : Par ι} {ρ : ℝ} {a : ℝ≥0∞} {F : Ser ι} {φ : ι → Ser (ι ⊕ ι)} (G : Good p ρ a F φ) (ρ1 : ρ ≤ 1) (ha : a ≤ p.a0)
  {δ : ℝ} (d0 : 0 < δ) (dr : 2 * δ < ρ)
include G ρ1 ha d0 dr

omit G ha in
theorem rad : ρ - 2 * δ ≤ (ρ - δ) * (1 - δ) ∧ δ ≤ 1 ∧ 0 < ρ - δ ∧ 0 < ρ - 2 * δ ∧ δ < 1 := by
  refine ⟨by nlinarith, by linarith, by linarith, by linarith, by linarith⟩

/-- compositions with ζ after the loss 2δ -/
theorem Good.pow : ∃ ζ e, IsFr p.mz φ ζ e ∧ small ζ e ρ ≤ a ∧ Adapted ζ e ∧
    ∀ N : ι →₀ ℕ, nc (Wb (ρ - 2 * δ)) (∏ i, ζ i ^ N i) ≤ ENNReal.ofReal ((δ⁻¹) ^ (2 * Fintype.card ι)) * Wn (ρ - δ) N := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := rad ρ1 d0 dr
  obtain ⟨ζ, e, h, s, ad⟩ := G.adapted ha (by linarith)
  refine ⟨ζ, e, h, s, ad, fun N => ?_⟩
  have := lemma_two ad r3 ((small_mono r3.le (by linarith)).trans (s.trans (p.a1 ha))) (θ := 1 - δ) (by linarith) (by linarith) N
  rw [sub_sub_cancel] at this
  exact (Wb_mono r4.le r1 _).trans this

theorem v_bound (l : ι) : nc (Wn ρ) (vv p.mz φ l) ≤ 1 := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := rad ρ1 d0 dr
  have hP := isW_ball (ι := ι) (ρ := ρ) (by linarith)
  obtain ⟨s1, s2⟩ := p.rY ha ha
  refine (nc_fd ρ _).trans ((mm_bound hP (ym0 p.mz G.h0) (yp0 p.mz G.h0) (r := a) (fun i => ?_) (fun i => ?_) ?_ l).trans ?_)
  · exact (nc_rot_symm p.mn p.mz _ _).le.trans (G.nφ i)
  · exact (nc_rot p.mn p.mz _ _).le.trans (G.nφ i)
  · refine le_trans ?_ s2; gcongr; exact le_self_add
  · rw [two_mul]; exact s1

omit ρ1 ha d0 dr in
/-- m at the pair (φ,φ⁺) is the rotated v(ζ) -/
theorem mm_shift {ζ : ι → Ser (ι ⊕ ι)} {e : Ser (ι ⊕ ι)} (h : IsFr p.mz φ ζ e) (l : ι) :
    mm φ (pl p.lz φ) l = subst (fun i => rot p.mz (ζ i)) (vv p.mz φ l) := by
  have hz := hasSubst_of_constantCoeff_zero h.z0
  have a0 : ∀ s, constantCoeff ((lamv p.mu • (X : ι ⊕ ι → Ser (ι ⊕ ι))) s) = 0 := fun s => by
    rw [Pi.smul_apply', smul_eq_C_mul, map_mul, constantCoeff_X, mul_zero]
  have r : ∀ x : Ser (ι ⊕ ι), rot p.mz x = subst (lamv p.mu • (X : ι ⊕ ι → Ser (ι ⊕ ι))) x := fun x => by rw [rot_apply, rescale_eq_subst]
  have k : rot p.mz (subst ζ (vv p.mz φ l)) = subst (fun i => rot p.mz (ζ i)) (vv p.mz φ l) := by
    rw [rot_apply, rescale_subst _ hz (hasSubst_of_constantCoeff_zero fun i => by rw [const_rescale, h.z0])]; rfl
  rw [← k, h.hv, Treschev.N.mz, r, mm_map a0 (ym0 p.mz G.h0) (yp0 p.mz G.h0)]
  congr 1
  · funext i; rw [← r, ym, RingEquiv.apply_symm_apply]
  · funext i; rw [← r, yp, rot_twice]; rfl

/-- **The bound of S(φ+t,φ⁺+t')** through F∘v only -/
theorem Good.lift (F' : Ser ι) : nc (Ph (Wb (ρ - 2 * δ)) (yi p δ)⁻¹) (hat (el φ (pl p.lz φ)) (SF F')) ≤ lf ι δ * nc (Wn ρ) (subst (vv p.mz φ) F') := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := rad ρ1 d0 dr
  obtain ⟨ζ, e, h, s, ad, hN⟩ := G.pow ρ1 ha d0 dr
  obtain ⟨J, hJ, nJ⟩ := G.J (by linarith) ha
  have hP := isW_ball (ι := ι) (ρ := ρ - 2 * δ) r4.le
  have n1 := n_pos (ι := ι)
  have l8 := LM_ge p d0 r2
  have q0 := qr_pos p d0 r2
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set L : ℝ := (δ⁻¹) ^ (2 * Fintype.card ι)
  set c : ℝ := p.cJ.toReal
  have c0 : 0 ≤ c := ENNReal.toReal_nonneg
  have cc : p.cJ = ENNReal.ofReal c := (ENNReal.ofReal_toReal p.cJ_fin).symm
  have L1 : 1 ≤ L := one_le_pow₀ ((one_le_inv₀ d0).mpr r2)
  set t : ℝ := 2 ^ Fintype.card ι
  have t1 : 1 ≤ t := one_le_pow₀ (by norm_num)
  set M := LM' p δ
  have hM : M = 8 * n * (c + 1) * L ^ 2 * t := rfl
  set s' := δ / n
  have s0 : 0 < s' := by positivity
  have s1 : s' ≤ 1 := div_le_one_of_le₀ (r2.trans n1) (by linarith)
  set x := s' / M
  have x0 : 0 < x := by positivity
  have x1 : x ≤ 1 / 8 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hq : qr p δ = x * s' / M := rfl
  have q1 : qr p δ ≤ 1 := by rw [hq, div_le_one (by linarith)]; nlinarith
  have w1 : ENNReal.ofReal (qr p δ) ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal q1
  obtain ⟨g1, g2⟩ := p.rY ha le_rfl
  have cond : Fintype.card ι * (ENNReal.ofReal L * p.cJ * (ENNReal.ofReal (qr p δ) * 2 + ENNReal.ofReal L * ENNReal.ofReal (2 ^ Fintype.card ι * (2 * x) ^ 2) * 1)) ≤ ENNReal.ofReal (x * s') := by
    have : (Fintype.card ι : ℝ≥0∞) = ENNReal.ofReal n := (ENNReal.ofReal_natCast _).symm
    rw [this, cc, mul_one, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have M0 : 0 < M := by linarith
    have a1 : 8 * (n * L * c) ≤ M := by
      rw [hM]
      calc 8 * (n * L * c) = 8 * n * c * (L * 1) * 1 := by ring
        _ ≤ 8 * n * (c + 1) * (L * L) * t := by gcongr; linarith
        _ = _ := by ring
    have a2 : 8 * (n * L ^ 2 * c * t) ≤ M := by
      rw [hM]
      calc 8 * (n * L ^ 2 * c * t) = 8 * n * c * L ^ 2 * t := by ring
        _ ≤ _ := by gcongr; linarith
    have b1 : n * L * c * (qr p δ * 2) ≤ x * s' / 4 := by
      rw [hq]
      calc _ = 8 * (n * L * c) * (x * s' / M / 4) := by ring
        _ ≤ M * (x * s' / M / 4) := by gcongr
        _ = _ := by field_simp
    have b2 : n * L ^ 2 * c * t * (4 * x ^ 2) ≤ x * s' / 2 := by
      calc _ = 8 * (n * L ^ 2 * c * t) * (x * x / 2) := by ring
        _ ≤ M * (x * x / 2) := by gcongr
        _ = x * (M * x) / 2 := by ring
        _ = _ := by rw [show M * x = s' by simp only [x]; field_simp]
    have xs : 0 ≤ x * s' := by positivity
    calc _ = n * L * c * (qr p δ * 2) + n * L ^ 2 * c * t * (4 * x ^ 2) := by simp only [t]; ring
      _ ≤ _ := by linarith
  have main := lift_S hP (y := φ) (y' := pl p.lz φ) G.h0 (pl0 p.lz φ G.h0) (r := a) (Y := p.a0) (fun i => (Wb_mono r4.le (by linarith) _).trans (G.nφ i))
    (fun i => (nc_rot p.ln p.lz _ _).le.trans ((Wb_mono r4.le (by linarith) _).trans (G.nφ i))) p.a0_fin g2 g1
    (z := fun i => rot p.mz (ζ i)) (fun i => (const_rescale _ _).trans (h.z0 i)) (ρ := ρ) (ρ' := ρ - δ) (s := s') (x := x) (B := ENNReal.ofReal L) r3.le (by linarith) s0.le
    (by simp only [s']; rw [mul_div_cancel₀ _ (by linarith : n ≠ 0)]; linarith) x0.le (by linarith)
    (fun K => by
      have : ∏ i, rot p.mz (ζ i) ^ K i = rot p.mz (∏ i, ζ i ^ K i) := by rw [map_prod]; exact prod_congr rfl fun i _ => (map_pow _ _ _).symm
      rw [this, nc_rot p.mn]; exact hN K)
    (v := vv p.mz φ) (vv0 p.mz G.h0) hJ (V := 1) (c := p.cJ) (fun l => v_bound G ρ1 ha d0 dr l)
    (fun i l => (nc_mono (fun N => ENNReal.ofReal_le_ofReal (W_mono r3.le (by linarith) N)) _).trans (nJ i l)) (fun l => mm_shift G h l)
    (q := ENNReal.ofReal (qr p δ)) w1 cond F'
  rw [yi, inv_inv]
  refine main.trans (le_of_eq ?_)
  rw [lf]; ring
end
end Treschev.N
#print axioms Treschev.N.Good.lift
#print axioms Treschev.N.yi_big
