import Treschev.N.Normal
import Treschev.N.Conjecture
/-! # From directions of chords to impact points

y is the direction of a chord (up to the sign (-1)^k), S(y,y') = (g+g') G(m), m = (y+y')/(g+g'), G the support function.
The impact point between the chords y and y' is β = ∇G(m), its height is H = G(m) - m·β, and the Euler–Lagrange equation says that
the next chord β + β⁺ is parallel to (φ, g(φ)): g(φ)(β+β⁺) = φ(H+H⁺). -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The partial derivatives of S -/
theorem gs_D (j : ι) : gs * D j (gs : Ser ι) = -X j := by
  have h := congrArg (D j) (gs_sq (ι := ι))
  have o : D j (1 : Ser ι) = 0 := by have := D_C j (1 : ℂ); rwa [map_one] at this
  rw [D_sq, map_sub, o, map_sum, sum_congr rfl fun i _ => by rw [D_sq, D_X]] at h
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, zero_sub] at h
  have c : (C (1 / 2 : ℂ) : Ser ι) * C 2 = 1 := by rw [← map_mul]; norm_num
  linear_combination C (1 / 2 : ℂ) * h - (gs * D j gs + X j) * c

theorem mm_GG {β : Type*} {y y' : ι → Ser β} (h : ∀ i, constantCoeff (y i) = 0) (h' : ∀ i, constantCoeff (y' i) = 0) (i) :
    mm y y' i * GG y y' = y i + y' i := by
  rw [mm, mul_assoc, MvPowerSeries.inv_mul_cancel _ (by rw [GG_zero h h']; norm_num), mul_one]

/-- the vector to which the variable s belongs -/
def side {β : Type*} (y y' : ι → Ser β) : ι ⊕ ι → ι → Ser β := Sum.elim (fun _ => y) fun _ => y'

theorem GG_D (s : ι ⊕ ι) : subst (side (fun i => X (Sum.inl i)) (fun i => X (Sum.inr i)) s) (gs : Ser ι) *
    D s (GG (fun i : ι => (X (Sum.inl i) : Ser (ι ⊕ ι))) fun i => X (Sum.inr i)) = -X s := by
  have hl := hasSubst_of_constantCoeff_zero (X0 (ι := ι) (β := ι ⊕ ι) Sum.inl)
  have hr := hasSubst_of_constantCoeff_zero (X0 (ι := ι) (β := ι ⊕ ι) Sum.inr)
  rw [GG, map_add, chain hl, chain hr]
  rcases s with j | j
  · have := congrArg (subst fun i : ι => (X (Sum.inl i) : Ser (ι ⊕ ι))) (gs_D j)
    rw [subst_mul hl, ← sb_apply hl (-X j), map_neg, sb_apply, subst_X hl] at this
    simp only [D_X, Sum.inl.injEq, reduceCtorEq, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, ite_false, sum_const_zero, add_zero, side, Sum.elim_inl]
    exact this
  · have := congrArg (subst fun i : ι => (X (Sum.inr i) : Ser (ι ⊕ ι))) (gs_D j)
    rw [subst_mul hr, ← sb_apply hr (-X j), map_neg, sb_apply, subst_X hr] at this
    simp only [D_X, Sum.inr.injEq, reduceCtorEq, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, ite_false, sum_const_zero, zero_add, side, Sum.elim_inr]
    exact this

/-- impact point β_j = ∂_jG(m) -/
noncomputable def bt {β : Type*} (G : Ser ι) (y y' : ι → Ser β) (j : ι) : Ser β := subst (mm y y') (D j G)
/-- height H = G(m) - m·∇G(m) -/
noncomputable def ht {β : Type*} (G : Ser ι) (y y' : ι → Ser β) : Ser β := subst (mm y y') G - ∑ i, mm y y' i * bt G y y' i

theorem SF_D (G : Ser ι) (s : ι ⊕ ι) : subst (side (fun i => X (Sum.inl i)) (fun i => X (Sum.inr i)) s) (gs : Ser ι) * D s (SF G) =
    subst (side (fun i => X (Sum.inl i)) (fun i => X (Sum.inr i)) s) (gs : Ser ι) * bt G (fun i => X (Sum.inl i)) (fun i => X (Sum.inr i)) (s.elim id id) -
      X s * ht G (fun i => X (Sum.inl i)) fun i => X (Sum.inr i) := by
  set Yl : ι → Ser (ι ⊕ ι) := fun i => X (Sum.inl i)
  set Yr : ι → Ser (ι ⊕ ι) := fun i => X (Sum.inr i)
  have l0 : ∀ i, constantCoeff (Yl i) = 0 := X0 _
  have r0 : ∀ i, constantCoeff (Yr i) = 0 := X0 _
  have hm := hasSubst_of_constantCoeff_zero (mm_zero l0 r0)
  have N := GG_D (ι := ι) s
  have dm : ∀ i, GG Yl Yr * D s (mm Yl Yr i) = (if s.elim id id = i then 1 else 0) - mm Yl Yr i * D s (GG Yl Yr) := fun i => by
    have h := congrArg (D s) (mm_GG l0 r0 i)
    rw [D_mul, map_add] at h
    have e : D s (Yl i) + D s (Yr i) = if s.elim id id = i then 1 else 0 := by
      simp only [Yl, Yr, D_X]; rcases s with j | j <;> by_cases hj : j = i <;> simp [hj]
    rw [e] at h; linear_combination h
  have main : D s (SF G) = bt G Yl Yr (s.elim id id) + D s (GG Yl Yr) * ht G Yl Yr := by
    rw [SF, D_mul, chain hm, mul_sum]
    have : ∀ i, GG Yl Yr * (D s (mm Yl Yr i) * subst (mm Yl Yr) (D i G)) =
        (if s.elim id id = i then bt G Yl Yr i else 0) - D s (GG Yl Yr) * (mm Yl Yr i * bt G Yl Yr i) := fun i => by
      rw [← mul_assoc, dm]; simp only [bt]; split_ifs <;> ring
    rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ _), ← mul_sum, ht]; ring
  rw [main]; linear_combination ht G Yl Yr * N

section sub
variable {β : Type*} {y y' : ι → Ser β} (h : ∀ i, constantCoeff (y i) = 0) (h' : ∀ i, constantCoeff (y' i) = 0)
include h h'
theorem el_l (i) : subst (el y y') (X (Sum.inl i) : Ser (ι ⊕ ι)) = y i := by rw [subst_X (hs_el h h')]; rfl
theorem el_r (i) : subst (el y y') (X (Sum.inr i) : Ser (ι ⊕ ι)) = y' i := by rw [subst_X (hs_el h h')]; rfl
theorem mm_el (l) : subst (el y y') (mm (fun i : ι => (X (Sum.inl i) : Ser (ι ⊕ ι))) (fun i => X (Sum.inr i)) l) = mm y y' l := by
  rw [mm_map (by rintro (i | i); exacts [h i, h' i]) (X0 _) (X0 _)]
  simp only [el_l h h', el_r h h']
theorem sub_el (F : Ser ι) : subst (el y y') (subst (mm (fun i : ι => (X (Sum.inl i) : Ser (ι ⊕ ι))) fun i => X (Sum.inr i)) F) = subst (mm y y') F := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (mm_zero (X0 _) (X0 _))) (hs_el h h')]
  simp only [mm_el h h']
theorem bt_el (G : Ser ι) (j) : subst (el y y') (bt G (fun i : ι => (X (Sum.inl i) : Ser (ι ⊕ ι))) (fun i => X (Sum.inr i)) j) = bt G y y' j := sub_el h h' _
theorem ht_el (G : Ser ι) : subst (el y y') (ht G (fun i : ι => (X (Sum.inl i) : Ser (ι ⊕ ι))) fun i => X (Sum.inr i)) = ht G y y' := by
  have hs := hs_el h h'
  rw [ht, subst_sub hs, sub_el h h', subst_sum' hs, ht]; congr 1
  exact sum_congr rfl fun i _ => by rw [subst_mul hs, mm_el h h', bt_el h h']
theorem SF_D_el (G : Ser ι) (s : ι ⊕ ι) : subst (side y y' s) (gs : Ser ι) * subst (el y y') (D s (SF G)) =
    subst (side y y' s) (gs : Ser ι) * bt G y y' (s.elim id id) - el y y' s * ht G y y' := by
  have hs := hs_el h h'
  have e : subst (el y y') (subst (side (fun i => X (Sum.inl i)) (fun i => X (Sum.inr i)) s) (gs : Ser ι) : Ser (ι ⊕ ι)) = subst (side y y' s) (gs : Ser ι) := by
    rcases s with j | j
    · simp only [side, Sum.elim_inl]; rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (X0 _)) hs]; simp only [el_l h h']
    · simp only [side, Sum.elim_inr]; rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (X0 _)) hs]; simp only [el_r h h']
  have := congrArg (subst (el y y')) (SF_D G s)
  rwa [subst_mul hs, subst_sub hs, subst_mul hs, subst_mul hs, e, bt_el h h', ht_el h h', subst_X hs] at this
end sub

variable {lam : ι → ℂ} (hl : ∀ i, lam i ≠ 0)
section star
variable {φ : ι → Ser (ι ⊕ ι)} (h0 : ∀ i, constantCoeff (φ i) = 0)
include h0
theorem rot_bt (G : Ser ι) (j) : rot hl (bt G (mi hl φ) φ j) = bt G φ (pl hl φ) j := by
  rw [← bt_el (mi0 hl φ h0) h0, ← rot_back hl φ h0, RingEquiv.apply_symm_apply, bt_el h0 (pl0 hl φ h0)]
theorem rot_ht (G : Ser ι) : rot hl (ht G (mi hl φ) φ) = ht G φ (pl hl φ) := by
  rw [← ht_el (mi0 hl φ h0) h0, ← rot_back hl φ h0, RingEquiv.apply_symm_apply, ht_el h0 (pl0 hl φ h0)]
/-- **(★)** the error of the Euler–Lagrange equation in terms of impact points -/
theorem err_star (G : Ser ι) (j) : subst φ (gs : Ser ι) * Err hl (SF G) φ j =
    subst φ (gs : Ser ι) * (bt G (mi hl φ) φ j + rot hl (bt G (mi hl φ) φ j)) - φ j * (ht G (mi hl φ) φ + rot hl (ht G (mi hl φ) φ)) := by
  have a := SF_D_el (mi0 hl φ h0) h0 G (Sum.inr j)
  have b := SF_D_el h0 (pl0 hl φ h0) G (Sum.inl j)
  simp only [side, el, Sum.elim_inl, Sum.elim_inr, id] at a b
  rw [Err, rot_bt hl h0, rot_ht hl h0, mul_add]
  simp only [el] at a b ⊢
  rw [a, b]; ring
end star

/-! ### Parity -/
/-- F(-x) -/
noncomputable def ng {β : Type*} : Ser β →+* Ser β := rescale fun _ => -1
theorem coeff_ng {β : Type*} (F : Ser β) (p) : coeff p (ng F) = (-1) ^ p.degree * coeff p F := by
  rw [ng, coeff_rescale, Finsupp.prod, prod_pow_eq_pow_sum]; rfl
theorem const_ng {β : Type*} (F : Ser β) : constantCoeff (ng F) = constantCoeff F := const_rescale _ _
theorem ng_odd_iff {β : Type*} (F : Ser β) : ng F = -F ↔ ∀ p : β →₀ ℕ, Even p.degree → coeff p F = 0 := by
  constructor
  · intro h p hp
    have := congrArg (coeff p) h
    rw [coeff_ng, hp.neg_one_pow, one_mul, map_neg] at this
    exact self_eq_neg.mp this
  · intro h; ext p; rw [coeff_ng, map_neg]
    rcases Nat.even_or_odd p.degree with e | e
    · rw [h p e]; simp
    · rw [e.neg_one_pow]; ring
theorem ng_subst {β κ : Type*} [Finite κ] {a : κ → Ser β} (a0 : ∀ i, constantCoeff (a i) = 0) (ha : ∀ i, ng (a i) = -a i) (F : Ser κ) :
    ng (subst a F) = subst a (ng F) := by
  have h := hasSubst_of_constantCoeff_zero a0
  have hn : HasSubst fun i => ng (a i) := hasSubst_of_constantCoeff_zero fun i => by rw [const_ng, a0]
  have hX : HasSubst ((fun _ => -1 : κ → ℂ) • (X : κ → Ser κ)) := HasSubst.smul_X _
  rw [ng, rescale_subst _ h hn, ng, rescale_eq_subst (fun _ : κ => (-1 : ℂ)), subst_comp_subst_apply hX h]
  congr 1; funext i
  rw [Pi.smul_apply', smul_eq_C_mul, subst_mul h, subst_C, subst_X h, map_neg, map_one]
  have := ha i
  rw [ng] at this; rw [this]; ring
theorem ng_sqr {G : Ser ι} (h : Sqr G) : ng G = G := by
  have := (sqr_iff G).mp h fun _ => -1
  have e : ev1 (fun _ : ι => (-1 : ℤˣ)) = fun _ => -1 := funext fun i => by simp [ev1]
  rwa [e] at this
theorem ng_D {G : Ser ι} (h : Sqr G) (j) : ng (D j G) = -D j G := by
  have := D_rescale (fun _ : ι => (-1 : ℂ)) j G
  rw [show rescale (fun _ : ι => (-1 : ℂ)) G = G from ng_sqr h, map_neg, map_one] at this
  change _ = -1 * ng (D j G) at this
  linear_combination this
theorem gs_sqr : Sqr (gs : Ser ι) := (sqr_iff _).mpr fun ε => by
  have h : (rescale (ev1 ε) (gs : Ser ι)) ^ 2 = 1 - ∑ i, X i ^ 2 := by
    rw [← map_pow, gs_sq, map_sub, map_one, map_sum]; congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [map_pow, resc_X, mul_pow, ← map_pow, sq, ev1_sq, map_one, one_mul]
  exact Treschev.Conj.chord_unique one_ne_zero (h.trans gs_sq.symm) (by rw [const_rescale, gs_zero]) gs_zero
theorem ng_rot (F : Ser (ι ⊕ ι)) : ng (rot hl F) = rot hl (ng F) := by
  ext p; rw [coeff_ng, coeff_rot, coeff_rot, coeff_ng]; ring
theorem ng_rot_symm (F : Ser (ι ⊕ ι)) : ng ((rot hl).symm F) = (rot hl).symm (ng F) := by
  ext p; rw [coeff_ng, coeff_rot_symm, coeff_rot_symm, coeff_ng]; ring
theorem ng_mm {β : Type*} {y y' : ι → Ser β} (h : ∀ i, constantCoeff (y i) = 0) (h' : ∀ i, constantCoeff (y' i) = 0)
    (o : ∀ i, ng (y i) = -y i) (o' : ∀ i, ng (y' i) = -y' i) (l) : ng (mm y y' l) = -mm y y' l := by
  have g : ng (GG y y') = GG y y' := by rw [GG, map_add, ng_subst h o, ng_subst h' o', ng_sqr gs_sqr]
  have e := congrArg ng (mm_GG h h' l)
  rw [map_mul, map_add, g, o, o'] at e
  have n0 : GG y y' ≠ 0 := fun hc => by have := GG_zero h h'; rw [hc, map_zero] at this; norm_num at this
  exact mul_right_cancel₀ n0 (by linear_combination e + mm_GG h h' l)

/-- rotation by -λ -/
theorem conj_rot {ls : ι → ℂ} (e : ∀ i, lam i = -ls i) (F : Ser (ι ⊕ ι)) : Treschev.Conj.rot ls F = rot hl (ng F) := by
  rw [Treschev.Conj.rot, rot_apply, ng, rescale_rescale]; congr 2; funext s
  rcases s with i | i
  · simp [lamv, e]
  · simp [lamv, e]
theorem conj_rot_symm {ls : ι → ℂ} (e : ∀ i, lam i = -ls i) (F : Ser (ι ⊕ ι)) : Treschev.Conj.rot ls⁻¹ F = (rot hl).symm (ng F) := by
  rw [Treschev.Conj.rot, rot_symm, ng, rescale_rescale]; congr 2; funext s
  rcases s with i | i
  · simp [lamv, e]
  · simp [lamv, e]

/-! ### Real series -/
/-- a real series as a complex one -/
noncomputable def cx (f : MvPowerSeries ι ℝ) : Ser ι := MvPowerSeries.map (algebraMap ℝ ℂ) f
omit [Fintype ι] [DecidableEq ι] in
theorem coeff_cx (f : MvPowerSeries ι ℝ) (N) : coeff N (cx f) = ((coeff N f : ℝ) : ℂ) := coeff_map _ _ _
theorem subst_cx {β : Type*} {a : ι → Ser β} (a0 : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries ι ℝ) : subst a f = subst a (cx f) := by
  have h := hasSubst_of_constantCoeff_zero a0
  ext p
  rw [coeff_subst (R := ℝ) h f p, coeff_subst (R := ℂ) h (cx f) p]
  refine finsum_congr fun d => ?_
  rw [coeff_cx]; rfl
omit [Fintype ι] [DecidableEq ι] in
theorem cx_D (f : MvPowerSeries ι ℝ) (j) : cx (pderiv (R := ℝ) j f) = D j (cx f) := by
  ext N; rw [coeff_cx, coeff_pderiv, coeff_D, coeff_cx]; push_cast; ring
omit [Fintype ι] [DecidableEq ι] in
theorem cx_inj {f f' : MvPowerSeries ι ℝ} (h : cx f = cx f') : f = f' := by
  ext N; have := congrArg (coeff N) h; rw [coeff_cx, coeff_cx] at this; exact_mod_cast this
end Treschev.N
#print axioms Treschev.N.err_star
#print axioms Treschev.N.ng_mm
#print axioms Treschev.N.subst_cx
