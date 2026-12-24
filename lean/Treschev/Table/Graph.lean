import Treschev.Table.Equation
set_option linter.deprecated false

/-! # The boundary as a graph and by its support function (Section 1.3, "Coordinates")

The boundary point with outer normal (sin t, cos t) is (g(t) sin t + g'(t) cos t, g(t) cos t - g'(t) sin t), where g is the support
function. Treschev describes the lower arc as the graph y = F(x), so that the upper arc is y = -F(x). -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

theorem emb_C (c : ℂ) : emb (PowerSeries.C c) = K c := ext_cf fun p => by
  rw [cf_emb, cf_K, PowerSeries.coeff_C]
  rcases p with ⟨a, b⟩
  by_cases h : a = 0 <;> by_cases h' : b = 0 <;> simp [h, h']

/-! ### One-variable substitution -/
theorem c0mul (a b : PowerSeries ℂ) : coeff 0 (a * b) = coeff 0 a * coeff 0 b := by simp
theorem sub_id (a : PowerSeries ℂ) : a.subst (X : PowerSeries ℂ) = a := X_subst a
section one
variable {v : PowerSeries ℂ} (v0 : coeff 0 v = 0)
include v0
theorem hs1 : HasSubst v := HasSubst.of_constantCoeff_zero' (by simpa using v0)
theorem sbsb {w : PowerSeries ℂ} (w0 : coeff 0 w = 0) (a : PowerSeries ℂ) : PowerSeries.subst w (PowerSeries.subst v a : PowerSeries ℂ) = PowerSeries.subst (PowerSeries.subst w v : PowerSeries ℂ) a :=
  subst_comp_subst_apply (hs1 v0) (hs1 w0) a
theorem sub_X : (X : PowerSeries ℂ).subst v = v := subst_X (hs1 v0)
theorem subst_c0 (a : PowerSeries ℂ) : coeff 0 (a.subst v) = coeff 0 a := by
  have := constantCoeff_subst_of_constantCoeff_zero (R := ℂ) (S := ℂ) (a := v) (by rw [coeff_zero_eq_constantCoeff_apply] at v0; exact v0) a
  rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]; exact this
theorem dd_subst (a : PowerSeries ℂ) : dd (a.subst v) = (dd a).subst v * dd v := derivative_subst (hs1 v0)
theorem subst_c1 (a : PowerSeries ℂ) : coeff 1 (a.subst v) = coeff 1 a * coeff 1 v := by
  have h := congrArg (coeff 0) (dd_subst v0 a)
  rw [c0mul, subst_c0 v0, coeff_dd, coeff_dd, coeff_dd] at h
  simpa using h
theorem cv_subst {a : PowerSeries ℂ} (ca : Cv (emb a)) (cv : Cv (emb v)) : Cv (emb (a.subst v)) := by
  rw [← comp_emb a v v0]; exact ca.comp cv (emb_ord v0)
end one

theorem dd_mul (a b : PowerSeries ℂ) : dd (a * b) = dd a * b + a * dd b := by
  unfold dd; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
theorem dd_neg (a : PowerSeries ℂ) : dd (-a) = -dd a := by unfold dd; exact map_neg _ _
theorem dd_sub (a b : PowerSeries ℂ) : dd (a - b) = dd a - dd b := by unfold dd; exact map_sub _ _ _
theorem cv_dd {a : PowerSeries ℂ} (h : Cv (emb a)) : Cv (emb (dd a)) := by
  obtain ⟨r, hr, h⟩ := h
  rw [← n1_emb] at h
  exact ⟨r / 2, by positivity, by rw [← n1_emb]; exact n1_dd_ne (by positivity) (by linarith) h⟩
theorem cv_cos : Cv (emb cosc) := ⟨1, one_pos, by rw [← n1_emb]; exact n1_cos zero_le_one⟩
theorem cv_sin : Cv (emb sinc) := ⟨1, one_pos, by rw [← n1_emb]; exact n1_sin zero_le_one⟩
theorem cv_embX : Cv (emb X) := ⟨1, one_pos, by rw [← n1_emb, n1_emb, emb_comp, comp_X ord_X, nm_X]; exact ENNReal.ofReal_ne_top⟩
theorem cos0 : coeff 0 cosc = 1 := by rw [coeff_cosc]; simp
theorem sin0 : coeff 0 sinc = 0 := by rw [coeff_sinc]; simp
theorem sin1 : coeff 1 sinc = 1 := by rw [coeff_sinc]; simp [← two_mul]

/-- sin² + cos² = 1 -/
theorem sin_cos : sinc * sinc + cosc * cosc = 1 := by
  refine PowerSeries.derivative.ext ?_ ?_
  · change dd (sinc * sinc + cosc * cosc) = dd 1
    rw [dd_add, dd_mul, dd_mul, dd_sin, dd_cos, show dd (1 : PowerSeries ℂ) = 0 from derivative_one]; ring
  · rw [← coeff_zero_eq_constantCoeff_apply, map_add, c0mul, c0mul, sin0, cos0]; simp

/-- the reciprocal of a convergent series -/
theorem cv_inv {a : PowerSeries ℂ} (a0 : coeff 0 a ≠ 0) (h : Cv (emb a)) : Cv (emb a⁻¹) := by
  have o : Ord 1 (emb (a - C (coeff 0 a))) := emb_ord (by rw [map_sub, coeff_zero_C, sub_self])
  have e : emb (a - C (coeff 0 a)) = emb a - K (coeff 0 a) := by rw [map_sub]; congr 1; exact emb_C _
  rw [e] at o
  obtain ⟨r, r0, H⟩ := (h.sub (cv_K _)).tiny o (s := ‖coeff 0 a‖ / 2) (by positivity)
  obtain ⟨I, hI, nI⟩ := exists_inv r (emb a) _ a0 (H r r0 le_rfl)
  have : emb a⁻¹ = I := by
    have i : emb a * emb a⁻¹ = 1 := by rw [← map_mul, PowerSeries.mul_inv_cancel _ (by simpa using a0), map_one]
    calc emb a⁻¹ = emb a⁻¹ * (emb a * I) := by rw [hI, mul_one]
      _ = I := by rw [← mul_assoc, mul_comm (emb a⁻¹), i, one_mul]
  exact ⟨r, r0, by rw [this]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top nI⟩

/-- Compositional inverse, with convergence and parity. -/
theorem exists_cinv {v : PowerSeries ℂ} (v0 : coeff 0 v = 0) (v1 : coeff 1 v ≠ 0) :
    ∃ w : PowerSeries ℂ, coeff 0 w = 0 ∧ coeff 1 w ≠ 0 ∧ w.subst v = X ∧ v.subst w = X ∧ (Cv (emb v) → Cv (emb w)) := by
  have c : v.constantCoeff = 0 := by simpa using v0
  have u : IsUnit (coeff 1 v) := isUnit_iff_ne_zero.mpr v1
  set w := v.substInvOfIsUnit u
  have w0 : coeff 0 w = 0 := by simp [w]
  have wv : w.subst v = X := subst_substInvOfIsUnit_left v c u
  have vw : v.subst w = X := subst_substInvOfIsUnit_right v c u
  refine ⟨w, w0, fun h => ?_, wv, vw, fun cv => ?_⟩
  · have := subst_c1 v0 w; rw [wv, h, zero_mul, coeff_one_X] at this; exact one_ne_zero this
  · set a := coeff 1 v
    -- v₁ = v / a is tangent to the identity
    have e0 : coeff 0 (C a⁻¹ * v) = 0 := by rw [coeff_C_mul, v0, mul_zero]
    have k0 : coeff 0 (C a⁻¹ * X : PowerSeries ℂ) = 0 := by rw [coeff_C_mul, coeff_zero_X, mul_zero]
    have cK : Cv (emb (C a⁻¹)) := by
      have : emb (C a⁻¹) = K a⁻¹ := by exact emb_C _
      rw [this]; exact cv_K _
    have m : comp (C a⁻¹ * v) (emb w) = emb (C a⁻¹ * X) := by
      rw [comp_emb _ _ w0]; congr 1
      rw [subst_mul (hs1 w0), vw]; congr 1
      exact subst_C a⁻¹
    exact cv_of_comp e0 (by rw [coeff_C_mul]; exact inv_mul_cancel₀ v1) (emb_ord k0) (emb_ord w0) m
      (by rw [map_mul]; exact cK.mul cv) (by rw [map_mul]; exact cK.mul cv_embX)

/-! ### The two descriptions of the boundary -/
/-- the abscissa of the point with normal angle t -/
noncomputable def px (g : PowerSeries ℂ) : PowerSeries ℂ := g * sinc + dd g * cosc
/-- the height of the point with normal angle t -/
noncomputable def py (g : PowerSeries ℂ) : PowerSeries ℂ := g * cosc - dd g * sinc

/-- The boundary with support function g is the graph of F: the lower point with abscissa `px g` has height -`py g`. -/
def IsGraph (g F : PowerSeries ℂ) : Prop := F.subst (px g) = -py g

/-- The series of the boundary is even: g and F(x) are even. The curvature radius g(0) + g''(0) and the curvature F''(0) are not zero. -/
structure Reg (g : PowerSeries ℂ) : Prop where
  even : ∀ i, Odd i → coeff i g = 0
  nz : coeff 0 g + 2 * coeff 2 g ≠ 0

variable {g F : PowerSeries ℂ}
theorem px0 (h : ∀ i, Odd i → coeff i g = 0) : coeff 0 (px g) = 0 := by
  rw [px, map_add, c0mul, c0mul, sin0, coeff_dd, h 1 odd_one]; simp
theorem dd_px : dd (px g) = (g + dd (dd g)) * cosc := by rw [px, dd_add, dd_mul, dd_mul, dd_sin, dd_cos]; ring
theorem dd_py : dd (py g) = -((g + dd (dd g)) * sinc) := by rw [py, dd_sub, dd_mul, dd_mul, dd_sin, dd_cos]; ring
theorem px1 : coeff 1 (px g) = coeff 0 g + 2 * coeff 2 g := by
  have h := congrArg (coeff 0) (dd_px (g := g))
  rw [coeff_dd, c0mul, map_add, coeff0_dd2, cos0] at h
  simpa using h
theorem py0 : coeff 0 (py g) = coeff 0 g := by
  rw [py, map_sub, c0mul, c0mul, sin0, cos0]; simp

/-- the slope of the graph at the point with normal angle t is tan t -/
theorem slope (h : Reg g) (hF : IsGraph g F) : (dd F).subst (px g) * cosc = sinc := by
  have e := congrArg dd hF
  rw [dd_subst (px0 h.even), dd_neg, dd_py, dd_px, neg_neg] at e
  have n : g + dd (dd g) ≠ 0 := fun z => h.nz (by have := congrArg (coeff 0) z; rwa [map_add, coeff0_dd2, map_zero] at this)
  exact mul_left_cancel₀ n (by linear_combination e)

/-- the reflection x ↦ -x -/
noncomputable def flip (a : PowerSeries ℂ) : PowerSeries ℂ := rescale (-1 : ℂ) a
theorem coeff_flip (a : PowerSeries ℂ) (i) : coeff i (flip a) = (-1) ^ i * coeff i a := coeff_rescale _ _ _
theorem flip_eq (a : PowerSeries ℂ) : flip a = a.subst (-X : PowerSeries ℂ) := by
  rw [flip, rescale_eq_subst]; congr 1; simp
theorem flip_mul (a b : PowerSeries ℂ) : flip (a * b) = flip a * flip b := map_mul _ _ _
theorem flip_sub (a b : PowerSeries ℂ) : flip (a - b) = flip a - flip b := map_sub _ _ _
theorem flip_add (a b : PowerSeries ℂ) : flip (a + b) = flip a + flip b := map_add _ _ _
theorem flip_neg (a : PowerSeries ℂ) : flip (-a) = -flip a := map_neg _ _
theorem flip_even : flip g = g ↔ ∀ i, Odd i → coeff i g = 0 := by
  constructor
  · intro h i hi
    have := congrArg (coeff i) h
    rw [coeff_flip, hi.neg_one_pow] at this
    linear_combination -this / 2
  · intro h; ext i; rw [coeff_flip]
    rcases Nat.even_or_odd i with e | o
    · rw [e.neg_one_pow, one_mul]
    · rw [h i o, mul_zero]
theorem flip_dd (a : PowerSeries ℂ) : flip (dd a) = -dd (flip a) := by
  ext i; rw [coeff_flip, map_neg, coeff_dd, coeff_dd, coeff_flip, pow_succ]; ring
theorem flip_cos : flip cosc = cosc := flip_even.mpr fun i hi => by rw [coeff_cosc, hi.neg_pow]; simp
theorem flip_sin : flip sinc = -sinc := by
  have := flip_dd cosc; rw [flip_cos, dd_cos, flip_neg, neg_neg] at this; linear_combination -this
theorem subst_flip {v : PowerSeries ℂ} (v0 : coeff 0 v = 0) (a : PowerSeries ℂ) : flip (a.subst v) = a.subst (flip v) := by
  have h : HasSubst (-X : PowerSeries ℂ) := hs1 (by simp)
  rw [flip_eq, sbsb v0 (by simp), flip_eq v]
theorem subst_neg_arg {v : PowerSeries ℂ} (v0 : coeff 0 v = 0) (a : PowerSeries ℂ) : a.subst (-v) = (flip a).subst v := by
  have h : HasSubst (-X : PowerSeries ℂ) := hs1 (by simp)
  rw [flip_eq, sbsb (by simp) v0]; congr 1
  rw [← coe_substAlgHom (hs1 v0), map_neg, coe_substAlgHom, sub_X v0]
theorem subst_neg' {v : PowerSeries ℂ} (v0 : coeff 0 v = 0) (a : PowerSeries ℂ) : (-a).subst v = -a.subst v := by
  rw [← coe_substAlgHom (hs1 v0), map_neg]
theorem subst_inj {v a b : PowerSeries ℂ} (v0 : coeff 0 v = 0) (v1 : coeff 1 v ≠ 0) (h : a.subst v = b.subst v) : a = b := by
  obtain ⟨w, w0, -, -, vw, -⟩ := exists_cinv v0 v1
  have e : ∀ c : PowerSeries ℂ, PowerSeries.subst w (PowerSeries.subst v c : PowerSeries ℂ) = c := fun c => by
    rw [sbsb v0 w0, vw, sub_id]
  rw [← e a, h, e]

theorem flip_px (h : ∀ i, Odd i → coeff i g = 0) : flip (px g) = -px g := by
  rw [px, flip_add, flip_mul, flip_mul, flip_dd, flip_even.mpr h, flip_sin, flip_cos]; ring
theorem flip_py (h : ∀ i, Odd i → coeff i g = 0) : flip (py g) = py g := by
  rw [py, flip_sub, flip_mul, flip_mul, flip_dd, flip_even.mpr h, flip_sin, flip_cos]; ring

/-- Every support function with nonzero curvature radius gives exactly one graph; the graph is even, and convergent if g is. -/
theorem graph_of_support (h : Reg g) : ∃ F, IsGraph g F ∧ (∀ i, Odd i → coeff i F = 0) ∧ coeff 0 F = -coeff 0 g ∧
    (Cv (emb g) → Cv (emb F)) := by
  have p0 := px0 h.even
  have p1 : coeff 1 (px g) ≠ 0 := by rw [px1]; exact h.nz
  obtain ⟨w, w0, w1, wp, pw, cw⟩ := exists_cinv p0 p1
  have hF : IsGraph g ((-py g).subst w) := by
    rw [IsGraph, sbsb w0 p0, wp, sub_id]
  refine ⟨_, hF, flip_even.mp (subst_inj p0 p1 ?_), ?_, fun cg => ?_⟩
  · have := congrArg flip hF
    rw [subst_flip p0, flip_px h.even, subst_neg_arg p0, flip_neg, flip_py h.even] at this
    rw [this]; exact hF.symm
  · rw [subst_c0 w0, map_neg, py0]
  · have cp : Cv (emb (px g)) := by
      rw [px, map_add, map_mul, map_mul]; exact (cg.mul cv_sin).add ((cv_dd cg).mul cv_cos)
    have cq : Cv (emb (-py g)) := by
      rw [py, map_neg, map_sub, map_mul, map_mul]; exact ((cg.mul cv_cos).sub ((cv_dd cg).mul cv_sin)).neg
    exact cv_subst w0 cq (cw cp)
theorem graph_unique (h : Reg g) {F F' : PowerSeries ℂ} (hF : IsGraph g F) (hF' : IsGraph g F') : F' = F :=
  subst_inj (px0 h.even) (by rw [px1]; exact h.nz) (hF'.trans hF.symm)

/-- sin / cos and its inverse -/
theorem exists_arctan : ∃ T W : PowerSeries ℂ, T * cosc = sinc ∧ coeff 0 T = 0 ∧ coeff 0 W = 0 ∧ coeff 1 W ≠ 0 ∧ T.subst W = X ∧ W.subst T = X ∧
    Cv (emb W) ∧ flip W = -W := by
  have c0 : constantCoeff cosc ≠ 0 := by rw [← coeff_zero_eq_constantCoeff_apply, cos0]; exact one_ne_zero
  have hT : (sinc * cosc⁻¹) * cosc = sinc := by rw [mul_assoc, PowerSeries.inv_mul_cancel _ c0, mul_one]
  have T0 : coeff 0 (sinc * cosc⁻¹) = 0 := by rw [c0mul, sin0, zero_mul]
  have T1 : coeff 1 (sinc * cosc⁻¹) = 1 := by
    have h := congrArg (fun a => coeff 0 (dd a)) hT
    simp only [dd_mul (sinc * cosc⁻¹), dd_sin, dd_cos] at h
    rw [map_add, c0mul (dd _), c0mul (sinc * cosc⁻¹), T0, coeff_dd, cos0] at h
    simpa using h
  obtain ⟨W, W0, W1, wt, tw, cW⟩ := exists_cinv T0 (by rw [T1]; exact one_ne_zero)
  have fT : flip (sinc * cosc⁻¹) = -(sinc * cosc⁻¹) := by
    have h := congrArg flip hT
    rw [flip_mul, flip_cos, flip_sin] at h
    have n : cosc ≠ 0 := fun z => c0 (by rw [z, map_zero])
    exact mul_right_cancel₀ n (by linear_combination h + hT)
  refine ⟨_, W, hT, T0, W0, W1, tw, wt, cW ?_, ?_⟩
  · rw [map_mul]; exact cv_sin.mul (cv_inv (by rw [cos0]; exact one_ne_zero) cv_cos)
  · refine subst_inj T0 (by rw [T1]; exact one_ne_zero) ?_
    have h := congrArg flip wt
    rw [subst_flip T0, fT, subst_neg_arg T0] at h
    rw [h, subst_neg' T0, wt, flip_eq, sub_X (by simp)]

/-- The normal angle of the graph at x: tan A(x) = F'(x), and the support function of the graph. -/
theorem support_of_graph (h : ∀ i, Odd i → coeff i F = 0) (h2 : coeff 2 F ≠ 0) :
    ∃ g A : PowerSeries ℂ, Reg g ∧ IsGraph g F ∧ coeff 0 g = -coeff 0 F ∧ (Cv (emb F) → Cv (emb g)) ∧
      coeff 0 A = 0 ∧ (px g).subst A = X ∧ (∀ T, T * cosc = sinc → T.subst A = dd F) := by
  obtain ⟨T, W, hT, T0, W0, W1, tw, wt, cW, fW⟩ := exists_arctan
  have d0 : coeff 0 (dd F) = 0 := by rw [coeff_dd, h 1 odd_one, zero_mul]
  have d1 : coeff 1 (dd F) ≠ 0 := by rw [coeff_dd]; exact mul_ne_zero h2 (by norm_num)
  set A : PowerSeries ℂ := W.subst (dd F) with hA
  have A0 : coeff 0 A = 0 := by rw [hA, subst_c0 d0, W0]
  have A1 : coeff 1 A ≠ 0 := by rw [hA, subst_c1 d0]; exact mul_ne_zero W1 d1
  have TA : T.subst A = dd F := by rw [hA, ← sbsb W0 d0, tw, sub_X d0]
  obtain ⟨B, B0, B1, BA, AB, cB⟩ := exists_cinv A0 A1
  -- the slope at the point B(t) is tan t
  have sl : (dd F).subst B * cosc = sinc := by
    rw [← TA, sbsb A0 B0, AB, sub_id, hT]
  have sB : dd (F.subst B) * cosc = sinc * dd B := by rw [dd_subst B0]; linear_combination dd B * sl
  set g := B * sinc - F.subst B * cosc with hg
  have dg : dd g = B * cosc + F.subst B * sinc := by
    rw [hg, dd_sub, dd_mul, dd_mul, dd_sin, dd_cos]; linear_combination -sB
  have sc := sin_cos
  have gx : px g = B := by rw [px, dg, hg]; linear_combination B * sc
  have gy : py g = -F.subst B := by rw [py, dg, hg]; linear_combination -F.subst B * sc
  have fA : flip A = -A := by
    rw [hA, subst_flip d0, flip_dd, flip_even.mpr h, subst_neg_arg d0, fW, subst_neg' d0]
  have fB : flip B = -B := by
    have e := congrArg flip BA
    rw [subst_flip A0, fA, subst_neg_arg A0, flip_eq X, sub_X (by simp), ← BA, ← subst_neg' A0] at e
    exact subst_inj A0 A1 e
  have eg : ∀ i, Odd i → coeff i g = 0 := flip_even.mp (by
    rw [hg, flip_sub, flip_mul, flip_mul, subst_flip B0, fB, subst_neg_arg B0, flip_even.mpr h, flip_sin, flip_cos]; ring)
  refine ⟨g, A, ⟨eg, by rw [← px1, gx]; exact B1⟩, by rw [IsGraph, gx, gy, neg_neg], ?_, fun cF => ?_, A0, by rw [gx, BA], fun T' hT' => ?_⟩
  · rw [← py0, gy, map_neg, subst_c0 B0]
  · have cA := cv_subst d0 cW (cv_dd cF)
    have cB := cB cA
    rw [hg, map_sub, map_mul, map_mul]
    exact (cB.mul cv_sin).sub ((cv_subst B0 cF cB).mul cv_cos)
  · have n : cosc ≠ 0 := fun z => by have := cos0; rw [z, map_zero] at this; exact zero_ne_one this
    rw [mul_right_cancel₀ n (hT'.trans hT.symm), TA]

/-- F''(0) is not zero. -/
theorem graph_curv (h : Reg g) (hF : IsGraph g F) : coeff 2 F ≠ 0 := fun z => by
  have p0 := px0 h.even
  have e := congrArg (fun a => coeff 0 (dd a)) (slope h hF)
  have F1 : coeff 0 ((dd F).subst (px g)) = 0 := by
    have := congrArg (coeff 0) (slope h hF); rwa [c0mul, cos0, mul_one, sin0] at this
  have F2 : coeff 0 (dd (dd F)) = 0 := by rw [coeff0_dd2, z, mul_zero]
  simp only [dd_mul, dd_sin, dd_cos, map_add, c0mul, dd_subst p0, cos0] at e
  rw [F1, subst_c0 p0, F2] at e; simp at e

/-- **Section 1.3, "Coordinates".** One of the two series converges if and only if the other one does. -/
theorem graph_converges (h : Reg g) (hF : IsGraph g F) : Cv (emb F) ↔ Cv (emb g) := by
  obtain ⟨F', h', e', -, c'⟩ := graph_of_support h
  have eF := graph_unique h h' hF
  refine ⟨fun c => ?_, fun c => by rw [eF]; exact c' c⟩
  obtain ⟨g', A, r', hg', -, cg, A0, pA, -⟩ := support_of_graph (F := F) (by rw [eF]; exact e') (graph_curv h hF)
  -- the graph determines the support function
  have s := slope h hF
  have s' := slope r' hg'
  have key : ∀ {k : PowerSeries ℂ}, Reg k → IsGraph k F → k = px k * sinc - F.subst (px k) * cosc := fun {k} _ hk => by
    rw [show F.subst (px k) = -py k from hk, px, py]; linear_combination -k * sin_cos
  obtain ⟨T, W, hT, T0, W0, W1, tw, wt, -, -⟩ := exists_arctan
  have n : cosc ≠ 0 := fun z => by have := cos0; rw [z, map_zero] at this; exact zero_ne_one this
  have t1 := mul_right_cancel₀ n (s.trans hT.symm)
  have t2 := mul_right_cancel₀ n (s'.trans hT.symm)
  have d0 : coeff 0 (dd F) = 0 := by rw [eF, coeff_dd, e' 1 odd_one, zero_mul]
  have q0 := px0 h.even
  have q0' := px0 r'.even
  have d1 : coeff 1 (dd F) ≠ 0 := by rw [coeff_dd]; exact mul_ne_zero (graph_curv h hF) (by norm_num)
  obtain ⟨D, D0, D1, Dd, dD, -⟩ := exists_cinv d0 d1
  have pp : px g = px g' := by
    have a : ∀ {p : PowerSeries ℂ}, coeff 0 p = 0 → (dd F).subst p = T → p = D.subst T := fun {p} p0 hp => by
      rw [← hp, ← sbsb d0 p0, Dd, sub_X p0]
    rw [a q0 t1, a q0' t2]
  rw [key h hF, pp, ← key r' hg']; exact cg c
end Treschev
