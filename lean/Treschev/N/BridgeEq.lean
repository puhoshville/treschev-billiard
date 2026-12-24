import Treschev.N.Bridge
/-! # The conjugacy equation of Treschev is equivalent to the equation for (F, φ) -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem subst_neg' {β κ : Type*} {a : κ → Ser β} (ha : HasSubst a) (F : Ser κ) : subst a (-F) = -subst a F := by
  rw [← sb_apply ha, map_neg, sb_apply]

omit [DecidableEq ι] in
theorem crot_subst {β : Type*} (v : β → ℂ) {χ : ι → Ser (β ⊕ β)} (c0 : ∀ i, constantCoeff (χ i) = 0) (f : MvPowerSeries ι ℝ) :
    subst (fun i => Treschev.Conj.rot v (χ i)) f = Treschev.Conj.rot v (subst χ f) := by
  have d0 : ∀ i, constantCoeff (Treschev.Conj.rot v (χ i)) = 0 := fun i => by rw [Treschev.Conj.rot, const_rescale, c0]
  classical
  rw [subst_cx d0, subst_cx c0]
  exact (rescale_subst _ (hasSubst_of_constantCoeff_zero c0) (hasSubst_of_constantCoeff_zero d0) _).symm

/-- β = ∇G(m) and H = G(m) - m·β in terms of the Legendre transform -/
theorem point_facts {G K : Ser ι} {ξ : ι → Ser ι} (v0 : ∀ i, constantCoeff (D i G) = 0) (h2 : ∀ i, subst (fun j => D j G) (ξ i) = X i)
    (x0 : ∀ i, constantCoeff (ξ i) = 0) (hK : K = subst ξ G - ∑ i, ξ i * X i) (dK : ∀ i, D i K = -ξ i) {β : Type*} {y y' : ι → Ser β}
    (h : ∀ i, constantCoeff (y i) = 0) (h' : ∀ i, constantCoeff (y' i) = 0) :
    (∀ i, constantCoeff (bt G y y' i) = 0) ∧ subst (bt G y y') K = ht G y y' ∧ ∀ i, subst (bt G y y') (D i K) = -mm y y' i := by
  have m0 := mm_zero h h'
  have hm := hasSubst_of_constantCoeff_zero m0
  have hv := hasSubst_of_constantCoeff_zero v0
  have hx := hasSubst_of_constantCoeff_zero x0
  have key : ∀ F : Ser ι, subst (bt G y y') F = subst (mm y y') (subst (fun j => D j G) F) := fun F => by
    rw [subst_comp_subst_apply hv hm]; rfl
  refine ⟨fun i => by rw [bt, const_subst m0, v0], ?_, fun i => ?_⟩
  · have e : subst (fun j => D j G) K = G - ∑ i, X i * D i G := by
      rw [hK, subst_sub hv, subst_comp_subst_apply hx hv, subst_sum' hv]
      simp only [h2]
      congr 1
      · exact congrFun subst_self G
      · exact sum_congr rfl fun i _ => by rw [subst_mul hv, h2, subst_X hv]
    rw [key, e, subst_sub hm, subst_sum' hm, ht]; congr 1
    exact sum_congr rfl fun i _ => by rw [subst_mul hm, subst_X hm]; rfl
  · rw [key, dK, subst_neg' hv, h2, subst_neg' hm, subst_X hm]

variable {lam : ι → ℂ} (hl : ∀ i, lam i ≠ 0)
theorem gs_ne {φ : ι → Ser (ι ⊕ ι)} (h0 : ∀ i, constantCoeff (φ i) = 0) : constantCoeff (subst φ (gs : Ser ι)) = 1 := by rw [const_subst h0, gs_zero]
theorem gs_mi {φ : ι → Ser (ι ⊕ ι)} (h0 : ∀ i, constantCoeff (φ i) = 0) : subst (mi hl φ) (gs : Ser ι) = (rot hl).symm (subst φ (gs : Ser ι)) := by
  rw [rot_symm, rescale_subst _ (hasSubst_of_constantCoeff_zero h0) (hasSubst_of_constantCoeff_zero (mi0 hl φ h0))]; rfl
theorem ne_zero_of_const {β : Type*} {F : Ser β} (h : constantCoeff F ≠ 0) : F ≠ 0 := fun e => h (by rw [e, map_zero])
theorem const_rot' (F : Ser (ι ⊕ ι)) : constantCoeff (rot hl F) = constantCoeff F := const_rescale _ _
theorem const_rot_symm (F : Ser (ι ⊕ ι)) : constantCoeff ((rot hl).symm F) = constantCoeff F := const_rescale _ _

/-- **From directions to points**: a solution (G, φ) gives a solution of Treschev's equation. -/
theorem forward {G K : Ser ι} {ξ : ι → Ser ι} (hq : Sqr G) (v0 : ∀ i, constantCoeff (D i G) = 0) (h2 : ∀ i, subst (fun j => D j G) (ξ i) = X i)
    (x0 : ∀ i, constantCoeff (ξ i) = 0) (hK : K = subst ξ G - ∑ i, ξ i * X i) (dK : ∀ i, D i K = -ξ i) (sK : Sqr K)
    {φ : ι → Ser (ι ⊕ ι)} (h0 : ∀ i, constantCoeff (φ i) = 0) (oφ : ∀ i, ng (φ i) = -φ i) (hE : ∀ i, Err hl (SF G) φ i = 0)
    {ls : ι → ℂ} (e : ∀ i, lam i = -ls i) {f : MvPowerSeries ι ℝ} (hf : cx f = -K) {f₀ : ℝ} (hc : constantCoeff K = ((-f₀ : ℝ) : ℂ)) :
    ∃ l : Ser (ι ⊕ ι), l ^ 2 = Treschev.Conj.chordSq f (bt G (mi hl φ) φ) (fun i => Treschev.Conj.rot ls (bt G (mi hl φ) φ i)) ∧
      constantCoeff l = ((-2 * f₀ : ℝ) : ℂ) ∧
      ∀ j, Treschev.Conj.force f (bt G (mi hl φ) φ) (fun i => Treschev.Conj.rot ls⁻¹ (bt G (mi hl φ) φ i)) j * l +
        Treschev.Conj.force f (bt G (mi hl φ) φ) (fun i => Treschev.Conj.rot ls (bt G (mi hl φ) φ i)) j * Treschev.Conj.rot ls⁻¹ l = 0 := by
  have m0 := mi0 hl φ h0
  obtain ⟨c0, HK, DK⟩ := point_facts v0 h2 x0 hK dK m0 h0
  have star := fun j => err_star hl h0 G j
  have mG := fun j => mm_GG m0 h0 j
  have om : ∀ i, ng (mm (mi hl φ) φ i) = -mm (mi hl φ) φ i := ng_mm m0 h0 (fun i => by rw [mi, ng_rot_symm, oφ, map_neg]) oφ
  have oχ : ∀ i, ng (bt G (mi hl φ) φ i) = -bt G (mi hl φ) φ i := fun i => by
    rw [bt, ng_subst (mm_zero m0 h0) om, ng_D hq, subst_neg' (hasSubst_of_constantCoeff_zero (mm_zero m0 h0))]
  set χ := bt G (mi hl φ) φ
  have hχ := hasSubst_of_constantCoeff_zero c0
  set H := ht G (mi hl φ) φ
  have oH : ng H = H := by rw [← HK, ng_subst c0 oχ, ng_sqr sK]
  set γ := subst φ (gs : Ser ι)
  have γ1 : constantCoeff γ = 1 := gs_ne h0
  have γ2 : γ ^ 2 = 1 - ∑ i, φ i ^ 2 := subst_gs_sq h0
  have γn : γ ≠ 0 := ne_zero_of_const (by rw [γ1]; exact one_ne_zero)
  have oγ : ng γ = γ := by simp only [γ]; rw [ng_subst h0 oφ, ng_sqr gs_sqr]
  have st : ∀ j, γ * (χ j + rot hl (χ j)) = φ j * (H + rot hl H) := fun j => by have := star j; rw [hE, mul_zero] at this; linear_combination -this
  have fχ : subst χ f = -H := by rw [subst_cx c0, hf, subst_neg' hχ, HK]
  have pχ : ∀ j, subst χ (pderiv (R := ℝ) j f) = mm (mi hl φ) φ j := fun j => by
    rw [subst_cx c0, cx_D, hf, map_neg, subst_neg' hχ, DK, neg_neg]
  have r1 : ∀ i, Treschev.Conj.rot ls (χ i) = -rot hl (χ i) := fun i => by rw [conj_rot hl e, oχ, map_neg]
  have r2 : ∀ i, Treschev.Conj.rot ls⁻¹ (χ i) = -(rot hl).symm (χ i) := fun i => by rw [conj_rot_symm hl e, oχ, map_neg]
  have f1 : subst (fun i => Treschev.Conj.rot ls (χ i)) f = -rot hl H := by rw [crot_subst _ c0, fχ, conj_rot hl e, map_neg, oH, map_neg]
  have f2 : subst (fun i => Treschev.Conj.rot ls⁻¹ (χ i)) f = -(rot hl).symm H := by rw [crot_subst _ c0, fχ, conj_rot_symm hl e, map_neg, oH, map_neg]
  set l := (H + rot hl H) * γ⁻¹
  have lγ : l * γ = H + rot hl H := by simp only [l]; rw [mul_assoc, MvPowerSeries.inv_mul_cancel _ (by rw [γ1]; exact one_ne_zero), mul_one]
  have ol : ng l = l := by
    refine mul_right_cancel₀ γn ?_
    have := congrArg ng lγ
    rwa [map_mul, map_add, oγ, ng_rot, oH, ← lγ] at this
  refine ⟨l, ?_, ?_, fun j => ?_⟩
  · refine mul_right_cancel₀ (pow_ne_zero 2 γn) ?_
    rw [Treschev.Conj.chordSq, fχ, f1, add_mul, sum_mul, sum_congr rfl fun j _ => show (χ j - Treschev.Conj.rot ls (χ j)) ^ 2 * γ ^ 2 = φ j ^ 2 * (H + rot hl H) ^ 2 by
      rw [r1]; linear_combination (γ * (χ j + rot hl (χ j)) + φ j * (H + rot hl H)) * st j, ← sum_mul]
    linear_combination (l * γ + (H + rot hl H)) * lγ - (H + rot hl H) ^ 2 * γ2
  · have h := congrArg constantCoeff lγ
    have cH : constantCoeff H = ((-f₀ : ℝ) : ℂ) := by rw [← HK, const_subst c0, hc]
    rw [map_mul, γ1, mul_one, map_add, const_rot', cH] at h
    rw [h]; push_cast; ring
  · have ls1 : Treschev.Conj.rot ls⁻¹ l = (rot hl).symm l := by rw [conj_rot_symm hl e, ol]
    have h1 := congrArg (rot hl).symm lγ
    have h3 := congrArg (rot hl).symm (st j)
    rw [map_mul, map_add, RingEquiv.symm_apply_apply] at h1
    rw [map_mul, map_mul, map_add, map_add, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at h3
    have h4 := mG j
    rw [GG, gs_mi hl h0] at h4
    have γ1' : constantCoeff ((rot hl).symm γ) = 1 := by rw [const_rot_symm, γ1]
    refine mul_right_cancel₀ (mul_ne_zero γn (ne_zero_of_const (by rw [γ1']; exact one_ne_zero))) ?_
    rw [Treschev.Conj.force, Treschev.Conj.force, r1, r2, pχ, fχ, f1, f2, ls1, zero_mul]
    change (rot hl).symm γ * ((rot hl).symm (χ j) + χ j) = mi hl φ j * ((rot hl).symm H + H) at h3
    change mm (mi hl φ) φ j * ((rot hl).symm γ + γ) = mi hl φ j + φ j at h4
    linear_combination (χ j + (rot hl).symm (χ j) - mm (mi hl φ) φ j * (H + (rot hl).symm H)) * (rot hl).symm γ * lγ +
      (χ j + rot hl (χ j) - mm (mi hl φ) φ j * (H + rot hl H)) * γ * h1 + (H + rot hl H) * h3 + (H + (rot hl).symm H) * st j -
      (H + (rot hl).symm H) * (H + rot hl H) * h4

/-- the coefficient of x_s in a linear form -/
theorem coeff_two (j : ι) (u v : ℂ) : coeff (Finsupp.single (Sum.inl j) 1) (C u * X (Sum.inl j) + C v * X (Sum.inr j) : Ser (ι ⊕ ι)) = u := by
  rw [map_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X, ite_eq_left rfl, ite_eq_right, mul_zero, add_zero, mul_one]
  intro h; have := DFunLike.congr_fun h (Sum.inl j); simp at this

/-- the linear part of χ -/
theorem chi_lin {ls : ι → ℂ} {f₀ : ℝ} {a : ι → ℝ} {f : MvPowerSeries ι ℝ} {χ : ι → Ser (ι ⊕ ι)} (h : Treschev.Conj.IsFormalSolution ls f₀ a f χ) (j : ι) :
    Eqn 2 (χ j) (C (a j : ℂ) * X (Sum.inl j) + C (a j : ℂ) * X (Sum.inr j)) := fun p hp => by
  have nX : ∀ {s t : ι ⊕ ι}, s ≠ t → coeff (Finsupp.single s 1) (X t : Ser (ι ⊕ ι)) = 0 := fun {s t} hst => by
    rw [coeff_X, ite_eq_right]; intro h; have := DFunLike.congr_fun h s; simp [Finsupp.single_apply, hst.symm] at this
  have eX : ∀ s : ι ⊕ ι, coeff (Finsupp.single s 1) (X s : Ser (ι ⊕ ι)) = 1 := fun s => by rw [coeff_X, ite_eq_left rfl]
  rw [map_add, coeff_C_mul, coeff_C_mul]
  by_cases d : p.degree = 0
  · rw [h.odd j p (by rw [d]; exact Even.zero), (Finsupp.degree_eq_zero_iff _).mp d]; simp
  · obtain ⟨s, rfl⟩ := degree_one (p := p) (by omega)
    have L : ∀ i, coeff (Finsupp.single (Sum.inl i) 1) (χ j) = if i = j then (a j : ℂ) else 0 := fun i => by
      split_ifs with hi
      · rw [hi]; exact h.linear_same j
      · exact h.linear_other j i hi
    rcases s with i | i
    · rw [L, nX (s := Sum.inl i) (t := Sum.inr j) (by simp)]
      split_ifs with hi
      · subst hi; rw [eX]; ring
      · rw [nX (by simpa using hi)]; ring
    · have r := h.real j (Finsupp.single (Sum.inl i) 1)
      rw [Finsupp.mapDomain_single, Sum.swap_inl, L] at r
      rw [r, nX (s := Sum.inr i) (t := Sum.inl j) (by simp)]
      split_ifs with hi
      · subst hi; rw [eX, Complex.conj_ofReal]; ring
      · rw [nX (by simpa using hi), map_zero]; ring

set_option maxHeartbeats 1600000 in
/-- **From points to directions**: a formal solution of Treschev's equation gives a formal solution (G, φ), and f is recovered from G. -/
theorem backward (hm : ∀ i, lam i ≠ -1) {ls : ι → ℂ} (e : ∀ i, lam i = -ls i) {f₀ : ℝ} (hf₀ : f₀ < 0) {a : ι → ℝ} (ha : ∀ j, 0 < a j)
    {f : MvPowerSeries ι ℝ} {χ : ι → Ser (ι ⊕ ι)} (h : Treschev.Conj.IsFormalSolution ls f₀ a f χ) :
    ∃ (G : Ser ι) (φ : ι → Ser (ι ⊕ ι)), Sqr G ∧ constantCoeff G = ((-f₀ : ℝ) : ℂ) ∧ Nrm φ ∧ (∀ i, Err hl (SF G) φ i = 0) ∧
      ∀ (ξ : ι → Ser ι) (K : Ser ι), (∀ i, constantCoeff (ξ i) = 0) → (∀ i, subst ξ (D i G) = X i) → K = subst ξ G - ∑ i, ξ i * X i → cx f = -K := by
  set F := cx f
  have sF : Sqr F := fun N hN => by
    have : ∃ i, Odd (N i) := by
      by_contra hc
      simp only [not_exists, Nat.not_odd_iff_even] at hc
      exact hN (Finsupp.mapRange (fun k => k / 2) rfl N) (Finsupp.ext fun i => by
        obtain ⟨k, hk⟩ := hc i
        rw [Finsupp.add_apply, Finsupp.mapRange_apply]; omega)
    simp only [F]; rw [coeff_cx, h.even N this, Complex.ofReal_zero]
  have oχ : ∀ i, ng (χ i) = -χ i := fun i => (ng_odd_iff _).mpr (h.odd i)
  have c0 : ∀ i, constantCoeff (χ i) = 0 := fun i => by rw [← coeff_zero_eq_constantCoeff_apply]; exact h.odd i 0 (by simp)
  have hχ := hasSubst_of_constantCoeff_zero c0
  have cF : constantCoeff F = (f₀ : ℂ) := by
    simp only [F]; rw [← coeff_zero_eq_constantCoeff_apply, coeff_cx, coeff_zero_eq_constantCoeff_apply, h.value]
  set u := subst χ F
  have uf : subst χ f = u := subst_cx c0 f
  have ou : ng u = u := by simp only [u]; rw [ng_subst c0 oχ, ng_sqr sF]
  have cu : constantCoeff u = (f₀ : ℂ) := by simp only [u]; rw [const_subst c0, cF]
  have r1 : ∀ i, Treschev.Conj.rot ls (χ i) = -rot hl (χ i) := fun i => by rw [conj_rot hl e, oχ, map_neg]
  have r2 : ∀ i, Treschev.Conj.rot ls⁻¹ (χ i) = -(rot hl).symm (χ i) := fun i => by rw [conj_rot_symm hl e, oχ, map_neg]
  have f1 : subst (fun i => Treschev.Conj.rot ls (χ i)) f = rot hl u := by rw [crot_subst _ c0, uf, conj_rot hl e, ou]
  have f2 : subst (fun i => Treschev.Conj.rot ls⁻¹ (χ i)) f = (rot hl).symm u := by rw [crot_subst _ c0, uf, conj_rot_symm hl e, ou]
  obtain ⟨l, l2, l0, EL⟩ := h.conjugacy
  have f0c : ((-2 * f₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith : (0 : ℝ) < -2 * f₀).ne'
  have ln : constantCoeff l ≠ 0 := by rw [l0]; exact f0c
  have ln0 := ne_zero_of_const ln
  have l2' : l ^ 2 = ∑ j, (χ j + rot hl (χ j)) ^ 2 + (u + rot hl u) ^ 2 := by
    rw [l2, Treschev.Conj.chordSq, uf, f1]; congr 1
    exact sum_congr rfl fun j _ => by rw [r1]; ring
  have ol : ng l = l := by
    refine Treschev.Conj.chord_unique ln ?_ (const_ng l) rfl
    rw [← map_pow, l2', map_add, map_sum, map_pow, map_add, ng_rot, ou]; congr 1
    exact sum_congr rfl fun j _ => by rw [map_pow, map_add, ng_rot, oχ, map_neg]; ring
  have ls1 : Treschev.Conj.rot ls⁻¹ l = (rot hl).symm l := by rw [conj_rot_symm hl e, ol]
  -- the direction of the chord
  set φ : ι → Ser (ι ⊕ ι) := fun j => (χ j + rot hl (χ j)) * l⁻¹
  have φl : ∀ j, φ j * l = χ j + rot hl (χ j) := fun j => by simp only [φ]; rw [mul_assoc, MvPowerSeries.inv_mul_cancel _ ln, mul_one]
  have h0 : ∀ j, constantCoeff (φ j) = 0 := fun j => by simp only [φ]; rw [map_mul, map_add, const_rot', c0, add_zero, zero_mul]
  set γ := subst φ (gs : Ser ι)
  have γ1 : constantCoeff γ = 1 := gs_ne h0
  have γl : γ * l = -(u + rot hl u) := by
    have w : (-(u + rot hl u) * l⁻¹) * l = -(u + rot hl u) := by rw [mul_assoc, MvPowerSeries.inv_mul_cancel _ ln, mul_one]
    have : γ = -(u + rot hl u) * l⁻¹ := by
      refine Treschev.Conj.chord_unique one_ne_zero ?_ γ1 ?_
      · refine mul_right_cancel₀ (pow_ne_zero 2 ln0) ?_
        have s : (∑ i, φ i ^ 2) * l ^ 2 = ∑ j, (χ j + rot hl (χ j)) ^ 2 := by
          rw [sum_mul]; exact sum_congr rfl fun j _ => by rw [← mul_pow, φl]
        rw [← mul_pow (-(u + rot hl u) * l⁻¹), w]
        simp only [γ]; rw [subst_gs_sq h0]
        linear_combination l2' - s
      · have := congrArg constantCoeff w
        rw [map_mul, map_neg, map_add, const_rot', cu, l0] at this
        exact mul_right_cancel₀ f0c (by rw [this]; push_cast; ring)
    rw [this, w]
  have m0 := mi0 hl φ h0
  -- the Euler–Lagrange equation says ∇f(χ) = m
  have pm : ∀ j, subst χ (D j F) = mm (mi hl φ) φ j := fun j => by
    have E := EL j
    rw [Treschev.Conj.force, Treschev.Conj.force, r1, r2, uf, f1, f2, ls1, subst_cx c0, cx_D] at E
    have a1 := congrArg (rot hl).symm (φl j)
    have a2 := congrArg (rot hl).symm γl
    rw [map_mul, map_add, RingEquiv.symm_apply_apply] at a1
    rw [map_mul, map_neg, map_add, RingEquiv.symm_apply_apply] at a2
    change mi hl φ j * _ = _ at a1
    have mG := mm_GG m0 h0 j
    have gn : GG (mi hl φ) φ ≠ 0 := ne_zero_of_const (by rw [GG_zero m0 h0]; norm_num)
    have lm : (rot hl).symm l ≠ 0 := ne_zero_of_const (by rw [const_rot_symm]; exact ln)
    refine mul_right_cancel₀ gn (mul_right_cancel₀ (mul_ne_zero ln0 lm) ?_)
    rw [mG, GG, gs_mi hl h0]
    change subst χ (D j F) * ((rot hl).symm γ + γ) * (l * (rot hl).symm l) = _
    linear_combination -E + subst χ (D j F) * l * a2 + subst χ (D j F) * (rot hl).symm l * γl - l * a1 - (rot hl).symm l * φl j
  -- linear parts
  have c2 : ((-2 * f₀ : ℝ) : ℂ) ≠ 0 := f0c
  set c : ℂ := ((-2 * f₀ : ℝ) : ℂ)
  have hm1 : ∀ i, 1 + lam i ≠ 0 := fun i h => hm i (by linear_combination h)
  have hm2 : ∀ i, 1 + (lam i)⁻¹ ≠ 0 := fun i h => hm1 i (by have := hl i; field_simp at h; linear_combination h)
  have a0 : ∀ i, (a i : ℂ) ≠ 0 := fun i => by exact_mod_cast (ha i).ne'
  set z1 : ι → ℂ := fun j => a j * (1 + lam j) * c⁻¹
  set z2 : ι → ℂ := fun j => a j * (1 + (lam j)⁻¹) * c⁻¹
  have z1n : ∀ j, z1 j ≠ 0 := fun j => mul_ne_zero (mul_ne_zero (a0 j) (hm1 j)) (inv_ne_zero c2)
  have z2n : ∀ j, z2 j ≠ 0 := fun j => mul_ne_zero (mul_ne_zero (a0 j) (hm2 j)) (inv_ne_zero c2)
  have φlin : ∀ j, Eqn 2 (φ j) (C (z1 j) * X (Sum.inl j) + C (z2 j) * X (Sum.inr j)) := fun j => by
    have i1 : Eqn 1 l⁻¹ (C c⁻¹) := eqn_one (by rw [constantCoeff_inv, l0, constantCoeff_C])
    have g1 := Eqn.gain (a := χ j + rot hl (χ j)) (by rw [map_add, const_rot', c0, add_zero]) i1
    have L := chi_lin h j
    have L' := L.rescale (lamv lam)
    have g2 := (L.add L').mul (Eqn.refl 2 (C c⁻¹ : Ser (ι ⊕ ι)))
    refine g1.trans (g2.trans ?_)
    rw [map_add, map_mul, map_mul, resc_C, resc_X, resc_X]
    simp only [z1, z2, lamv, Sum.elim_inl, Sum.elim_inr, map_mul, map_add, map_one]
    refine Eq.subst (motive := fun z => Eqn 2 _ z) ?_ (Eqn.refl 2 _)
    ring
  have nz : ∀ i, q2 F i ≠ 0 := fun j hq => by
    have A := (grad_lin sF j).subst_right c0
    rw [subst_mul hχ, subst_C, subst_X hχ, pm, hq, mul_zero, map_zero, zero_mul] at A
    have B := A.symm.trans ((mm_three m0 h0 j).mono (by norm_num))
    have B' := B (Finsupp.single (Sum.inl j) 1) (by simp)
    rw [map_zero, coeff_C_mul, map_add, mi, coeff_rot_symm, wt_single, pw_chi hl, φlin j _ (by simp), coeff_two] at B'
    simp only [lamv, Sum.elim_inl] at B'
    refine mul_ne_zero (mul_ne_zero (by norm_num : (1 / 2 : ℂ) ≠ 0) (z1n j)) (hm2 j) ?_
    linear_combination -B'
  obtain ⟨η, k, η0, h1, h2, hk, dk, sk, ck, -, -⟩ := legendre sF nz
  have v0 : ∀ i, constantCoeff (D i F) = 0 := fun i => by rw [(grad_lin sF i).const (n := 1), map_mul, constantCoeff_X, mul_zero]
  have hv := hasSubst_of_constantCoeff_zero v0
  have hη := hasSubst_of_constantCoeff_zero η0
  have dG : ∀ i, D i (-k) = η i := fun i => by rw [map_neg, dk, neg_neg]
  have sG : Sqr (-k) := fun N hN => by rw [map_neg, sk N hN, neg_zero]
  have kF : subst (fun j => D j F) k = F - ∑ i, X i * D i F := by
    rw [hk, subst_sub hv, subst_comp_subst_apply hη hv, subst_sum' hv]
    simp only [h2]
    congr 1
    · exact congrFun subst_self F
    · exact sum_congr rfl fun i _ => by rw [subst_mul hv, h2, subst_X hv]
  have pmf : (mm (mi hl φ) φ) = fun j => subst χ (D j F) := funext fun j => (pm j).symm
  have key : ∀ U : Ser ι, subst (mm (mi hl φ) φ) U = subst χ (subst (fun j => D j F) U) := fun U => by
    rw [subst_comp_subst_apply hv hχ, pmf]
  have b1 : ∀ j, bt (-k) (mi hl φ) φ j = χ j := fun j => by rw [bt, dG, key, h2, subst_X hχ]
  have b2 : ht (-k) (mi hl φ) φ = -u := by
    rw [ht, key, subst_neg' hv, kF, subst_neg' hχ, subst_sub hχ, subst_sum' hχ]
    simp only [b1, subst_mul hχ, subst_X hχ, pm]
    rw [sum_congr rfl fun i _ => mul_comm (χ i) (mm (mi hl φ) φ i)]; ring
  have hE : ∀ j, Err hl (SF (-k)) φ j = 0 := fun j => by
    have s := err_star hl h0 (-k) j
    rw [b1, b2] at s
    have γn : γ ≠ 0 := ne_zero_of_const (by rw [γ1]; exact one_ne_zero)
    refine (mul_eq_zero.mp (s.trans ?_)).resolve_left γn
    rw [map_neg]; change γ * _ - _ = 0
    linear_combination -γ * φl j + φ j * γl
  -- normalization of φ
  set t : ι ⊕ ι → ℂ := Sum.elim (fun j => (z1 j)⁻¹) fun j => (z2 j)⁻¹
  set Q : ι ⊕ ι → Ser (ι ⊕ ι) := fun s => C (t s) * X s
  have q0 : ∀ s, constantCoeff (Q s) = 0 := fun s => by simp only [Q]; rw [map_mul, constantCoeff_X, mul_zero]
  have hQ := hasSubst_of_constantCoeff_zero q0
  have rQ : ∀ s, rot hl (Q s) = C (lamv lam s) * Q s := fun s => by simp only [Q]; rw [map_mul, rot_apply, rot_apply, resc_C, resc_X]; ring
  refine ⟨-k, fun j => subst Q (φ j), sG, by rw [map_neg, ck, cF]; push_cast; ring, fun j => ?_, fun j => by rw [gauge_err hl q0 rQ _ h0, hE, subst_zero' hQ], fun ξ K x0 hx hK => ?_⟩
  · have e2 : subst Q (C (z1 j) * X (Sum.inl j) + C (z2 j) * X (Sum.inr j) : Ser (ι ⊕ ι)) = C (z1 j) * Q (Sum.inl j) + C (z2 j) * Q (Sum.inr j) := by
      rw [subst_add hQ, subst_mul hQ, subst_mul hQ, subst_C, subst_C, subst_X hQ, subst_X hQ]
    have := (φlin j).subst_right q0
    rw [e2] at this
    refine this.trans ?_
    simp only [Q, t, Sum.elim_inl, Sum.elim_inr]
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel₀ (z1n j), mul_inv_cancel₀ (z2n j), map_one, one_mul, one_mul]
    exact Eqn.refl _ _
  · have eξ : ξ = fun j => D j F := inverse_unique η0 x0 h1 fun i => by rw [← dG]; exact hx i
    rw [hK, eξ, subst_neg' hv, kF, sum_congr rfl fun i _ => mul_comm (D i F) (X i)]; ring
end Treschev.N
#print axioms Treschev.N.forward
#print axioms Treschev.N.backward
