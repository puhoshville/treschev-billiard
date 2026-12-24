import Treschev.N.Fix
import Treschev.N.Hat
import Treschev.N.Billiard
/-! # n dimensions: the bound for S(y+t, y'+t') -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {α β ι : Type*} [Fintype ι]

/-! ### The square root -/
theorem subst_gs_sq {a : ι → Ser β} (h : ∀ i, constantCoeff (a i) = 0) : (subst a (gs : Ser ι)) ^ 2 = 1 - ∑ i, a i ^ 2 := by
  have ha := hasSubst_of_constantCoeff_zero h
  rw [← subst_pow ha, gs_sq, subst_sub ha, subst_one' ha, ← sb_apply ha, map_sum]
  simp only [sb_apply, subst_pow ha, subst_X ha]

theorem two_enorm : ‖(2 : ℂ)‖ₑ = 2 := by rw [← ofReal_norm]; simp
theorem half_enorm : ‖(1 / 2 : ℂ)‖ₑ = 2⁻¹ := by
  rw [one_div, enorm_inv two_ne_zero, two_enorm]

/-- g(a) = 1 - h with ‖h‖ ≤ ∑ ‖a_i‖² -/
theorem gs_bound {P : (β →₀ ℕ) → ℝ≥0∞} (hP : IsW P) {a : ι → Ser β} (h : ∀ i, constantCoeff (a i) = 0) {r : ℝ≥0∞}
    (ha : ∀ i, nc P (a i) ≤ r) (hr : Fintype.card ι * r ^ 2 ≤ 1) : nc P (subst a (gs : Ser ι) - 1) ≤ Fintype.card ι * r ^ 2 := by
  set s := ∑ i, a i ^ 2
  have s0 : constantCoeff s = 0 := by simp [s, h]
  have ns : nc P s ≤ Fintype.card ι * r ^ 2 := by
    refine (nc_sum _ _).trans ((sum_le_sum fun i _ => (nc_pow hP _ 2).trans (pow_le_pow_left' (ha i) 2)).trans (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul]
  obtain ⟨w, ⟨w0, wb⟩, fix⟩ := exists_fix (κ := Unit) (fun w _ => C (1 / 2 : ℂ) * (s + w () * w ()))
    (fun w => constantCoeff (w ()) = 0 ∧ nc P (w ()) ≤ Fintype.card ι * r ^ 2) ⟨by simp, by rw [Pi.zero_apply, nc_zero]; exact zero_le⟩
    (fun w hw => ⟨by rw [map_mul, map_add, map_mul, s0, hw.1]; simp, by
      refine (nc_mul hP _ _).trans ?_
      rw [nc_C hP, half_enorm]
      calc _ ≤ 2⁻¹ * (Fintype.card ι * r ^ 2 + 1 * (Fintype.card ι * r ^ 2)) := by
            refine mul_le_mul' le_rfl ((nc_add _ _).trans (add_le_add ns ((nc_mul hP _ _).trans (mul_le_mul' (hw.2.trans hr) hw.2))))
        _ = (2⁻¹ * 2) * (Fintype.card ι * r ^ 2) := by ring
        _ = _ := by rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩)
    (fun w hw => ⟨by
        obtain ⟨b, hb, e⟩ := hw 1
        have := e () 0 (by simp)
        rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at this; rw [this]; exact hb.1,
      nc_limit fun k => by obtain ⟨b, hb, e⟩ := hw k; exact ⟨b (), hb.2, e ()⟩⟩)
    (fun n w w' hw hw' e _ => by
      have a1 := Eqn.gain hw.1 (e ())
      have a2 := Eqn.gain hw'.1 (e ())
      rw [mul_comm (w' ()) (w ())] at a2
      exact (Eqn.refl _ _).mul ((Eqn.refl _ _).add (a1.trans a2)))
  have f := congrFun fix ()
  have cc : (C (2 : ℂ) : Ser β) * C (1 / 2 : ℂ) = 1 := by rw [← map_mul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, map_one]
  have c2 : (C (2 : ℂ) : Ser β) = 2 := by rw [map_ofNat]
  have f2 : s + w () * w () = 2 * w () := by
    conv_rhs => rw [← f]
    rw [← c2, ← mul_assoc, cc, one_mul]
  have G := subst_gs_sq h
  set g := subst a (gs : Ser ι)
  have g0 : constantCoeff g = 1 := by rw [const_subst h, gs_zero]
  have z : (g - (1 - w ())) * (g + (1 - w ())) = 0 := by
    calc _ = g ^ 2 - (1 - 2 * w () + w () * w ()) := by ring
      _ = 0 := by rw [G, ← f2]; ring
  have ne : g + (1 - w ()) ≠ 0 := fun hh => by
    have := congrArg constantCoeff hh
    rw [map_add, map_sub, g0, w0, map_one, map_zero] at this; norm_num at this
  have : g - 1 = -w () := by
    have := (mul_eq_zero.mp z).resolve_right ne
    linear_combination this
  rw [this, nc_neg]; exact wb

section mm
variable {P : (β →₀ ℕ) → ℝ≥0∞} (hP : IsW P) {y y' : ι → Ser β} (h : ∀ i, constantCoeff (y i) = 0) (h' : ∀ i, constantCoeff (y' i) = 0)
  {r : ℝ≥0∞} (hy : ∀ i, nc P (y i) ≤ r) (hy' : ∀ i, nc P (y' i) ≤ r) (hr : Fintype.card ι * r ^ 2 ≤ 2⁻¹)
include hP h h' hy hy' hr
theorem GG_near : nc P (GG y y' - C 2) ≤ 1 := by
  have h1 : (2⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.mpr one_le_two
  have a := (gs_bound hP h hy (hr.trans h1)).trans hr
  have b := (gs_bound hP h' hy' (hr.trans h1)).trans hr
  have e : GG y y' - C 2 = (subst y gs - 1) + (subst y' gs - 1) := by
    rw [GG, show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]; ring
  rw [e]; exact (nc_add _ _).trans ((add_le_add a b).trans (ENNReal.inv_two_add_inv_two).le)
theorem GG_bound : nc P (GG y y') ≤ 3 := by
  have := GG_near hP h h' hy hy' hr
  calc _ = nc P ((GG y y' - C 2) + C 2) := by rw [sub_add_cancel]
    _ ≤ 1 + 2 := (nc_add _ _).trans (add_le_add this (by rw [nc_C hP, two_enorm]))
    _ = _ := by norm_num
theorem GG_inv : nc P (GG y y')⁻¹ ≤ 1 := by
  obtain ⟨H, e, b⟩ := exists_inv hP (GG y y') 2 two_ne_zero (by
    rw [two_enorm, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]; exact GG_near hP h h' hy hy' hr)
  have G2 : (GG y y')⁻¹ * GG y y' = 1 := MvPowerSeries.inv_mul_cancel _ (by rw [GG_zero h h']; norm_num)
  have : (GG y y')⁻¹ = H := by
    calc _ = (GG y y')⁻¹ * (GG y y' * H) := by rw [e, mul_one]
      _ = _ := by rw [← mul_assoc, G2, one_mul]
  rw [this]; refine b.trans ?_
  rw [two_enorm, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
theorem mm_bound (l : ι) : nc P (mm y y' l) ≤ 2 * r := by
  rw [mm]
  calc _ ≤ (r + r) * 1 := (nc_mul hP _ _).trans (mul_le_mul' ((nc_add _ _).trans (add_le_add (hy l) (hy' l))) (GG_inv hP h h' hy hy' hr))
    _ = _ := by ring
end mm

section mapmm
variable {a : β → Ser α} [Fintype β] (a0 : ∀ i, constantCoeff (a i) = 0) {y y' : ι → Ser β} (h : ∀ i, constantCoeff (y i) = 0)
  (h' : ∀ i, constantCoeff (y' i) = 0)
include a0 h h'
omit [Fintype β] in
theorem GG_map [Finite β] : subst a (GG y y') = GG (fun i => subst a (y i)) fun i => subst a (y' i) := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero a0
  rw [GG, subst_add ha, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h) ha, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h') ha]; rfl
theorem mm_map (l : ι) : subst a (mm y y' l) = mm (fun i => subst a (y i)) (fun i => subst a (y' i)) l := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero a0
  have c : ∀ {z : ι → Ser β}, (∀ i, constantCoeff (z i) = 0) → ∀ i, constantCoeff (subst a (z i)) = 0 := fun hz i => constantCoeff_subst_eq_zero ha a0 (hz i)
  have G1 : GG y y' * (GG y y')⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (by rw [GG_zero h h']; norm_num)
  have G2 := MvPowerSeries.mul_inv_cancel (GG (fun i => subst a (y i)) fun i => subst a (y' i)) (by rw [GG_zero (c h) (c h')]; norm_num)
  have I : subst a (GG y y')⁻¹ = (GG (fun i => subst a (y i)) fun i => subst a (y' i))⁻¹ := by
    have := congrArg (subst a) G1
    rw [subst_mul ha, GG_map a0 h h', subst_one' ha] at this
    calc _ = ((GG (fun i => subst a (y i)) fun i => subst a (y' i)) * (GG (fun i => subst a (y i)) fun i => subst a (y' i))⁻¹) * subst a (GG y y')⁻¹ := by rw [G2, one_mul]
      _ = ((GG (fun i => subst a (y i)) fun i => subst a (y' i)) * subst a (GG y y')⁻¹) * (GG (fun i => subst a (y i)) fun i => subst a (y' i))⁻¹ := by ring
      _ = _ := by rw [this, one_mul]
  rw [mm, subst_mul ha, subst_add ha, I]; rfl
end mapmm

/-! ### The lift of S -/
section lift
variable [Fintype α] [DecidableEq ι] {P : (α →₀ ℕ) → ℝ≥0∞} (hP : IsW P) {y y' : ι → Ser α} (h : ∀ i, constantCoeff (y i) = 0)
  (h' : ∀ i, constantCoeff (y' i) = 0) {r Y : ℝ≥0∞} (hy : ∀ i, nc P (y i) ≤ r) (hy' : ∀ i, nc P (y' i) ≤ r) (Yt : Y ≠ ⊤)
  (hr : Fintype.card ι * (r + Y) ^ 2 ≤ 2⁻¹) (r1 : r + Y ≤ 1)
  {z : ι → Ser α} (z0 : ∀ i, constantCoeff (z i) = 0) {ρ ρ' s x : ℝ} {B : ℝ≥0∞} (hρ' : 0 ≤ ρ') (hρ : 0 < ρ) (s0 : 0 ≤ s)
  (hs : ρ' + Fintype.card ι * s ≤ ρ) (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2) (hZ : ∀ K : ι →₀ ℕ, nc P (∏ i, z i ^ K i) ≤ B * Wn ρ' K)
  {v : ι → Ser ι} (v0 : ∀ i, constantCoeff (v i) = 0) {J : Matrix ι ι (Ser ι)} (hJ : Jac v * J = 1) {V c : ℝ≥0∞}
  (hV : ∀ l, nc (Wn ρ) (v l) ≤ V) (hc : ∀ i l, nc (Wn ρ') (J i l) ≤ c) (hm : ∀ l, mm y y' l = subst z (v l))
  {q : ℝ≥0∞} (q1 : q ≤ 1)
  (small : Fintype.card ι * (B * c * (q * 2 + B * ENNReal.ofReal (2 ^ Fintype.card ι * (2 * x) ^ 2) * V)) ≤ ENNReal.ofReal (x * s))
include hP h h' hy hy' Yt hr r1 z0 hρ' hρ s0 hs x0 x1 hZ v0 hJ hV hc hm q1 small

/-- **The bound for S(w+t)**, |t| ≤ qY, in terms of Q = F∘v only. -/
theorem lift_S (F : Ser ι) : nc (Ph P (q * Y)) (hat (Sum.elim y y') (SF F)) ≤
    3 * (B * ENNReal.ofReal (2 ^ Fintype.card ι) * nc (Wn ρ) (subst v F)) := by
  set w : ι ⊕ ι → Ser α := Sum.elim y y'
  have w0 : ∀ i, constantCoeff (w i) = 0 := by rintro (i | i); exacts [h i, h' i]
  have nw : ∀ i, nc P (w i) ≤ r := by rintro (i | i); exacts [hy i, hy' i]
  set yh : ι → Ser (α ⊕ (ι ⊕ ι)) := fun i => em (y i) + tr (Sum.inl i)
  set yh' : ι → Ser (α ⊕ (ι ⊕ ι)) := fun i => em (y' i) + tr (Sum.inr i)
  have eh : (fun i => em (w i) + tr i : ι ⊕ ι → Ser (α ⊕ (ι ⊕ ι))) = Sum.elim yh yh' := by funext i; rcases i with i | i <;> rfl
  have yh0 : ∀ i, constantCoeff (yh i) = 0 := fun i => hw0 w0 (Sum.inl i)
  have yh0' : ∀ i, constantCoeff (yh' i) = 0 := fun i => hw0 w0 (Sum.inr i)
  have bd : ∀ {t : ℝ≥0∞}, t ≤ Y → ∀ i, nc (Ph P t) (em (w i) + tr i : Ser (α ⊕ (ι ⊕ ι))) ≤ r + Y := fun ht i =>
    (nc_add _ _).trans (add_le_add ((nc_em P _ _).trans (nw i)) ((nc_tr hP _ i).le.trans ht))
  have qY : q * Y ≤ Y := mul_le_of_le_one_left' q1
  have qt : q * Y ≠ ⊤ := ne_top_of_le_ne_top Yt qY
  have hPq := isW_Ph (κ := ι ⊕ ι) hP qt
  -- the lift of m
  set M : ι → Ser (ι ⊕ ι) := fun l => mm (fun i => X (Sum.inl i)) (fun i => X (Sum.inr i)) l
  have hM : ∀ l, hat w (M l) = mm yh yh' l := fun l => by
    have hh : HasSubst (Sum.elim yh yh') := hs_sum yh0 yh0'
    rw [hat, eh, mm_map (by rintro (i | i); exacts [yh0 i, yh0' i]) (X0 _) (X0 _)]
    congr 1 <;> funext i <;> rw [subst_X hh] <;> rfl
  have Mw : ∀ l, subst (Sum.elim X 0) (hat w (M l)) = subst z (v l) := fun l => by
    have hh : HasSubst w := hasSubst_of_constantCoeff_zero w0
    rw [ev_hat0 w0, ← hm, mm_map w0 (X0 _) (X0 _)]
    congr 1 <;> funext i <;> rw [subst_X hh] <;> rfl
  have MY : ∀ l, nc (Ph P Y) (hat w (M l)) ≤ 2 := fun l => by
    rw [hM]
    refine (mm_bound (isW_Ph hP Yt) yh0 yh0' (fun i => bd le_rfl (Sum.inl i)) (fun i => bd le_rfl (Sum.inr i)) hr l).trans ?_
    calc _ ≤ 2 * 1 := mul_le_mul' le_rfl r1
      _ = 2 := mul_one _
  set Δ : ι → Ser (α ⊕ (ι ⊕ ι)) := fun l => hat w (M l) - em (subst z (v l))
  have hΔ : ∀ l, nc (Ph P (q * Y)) (Δ l) ≤ q * 2 := fun l => by
    have := gain_scale hP q1 Yt (hat w (M l))
    rw [Mw] at this; exact this.trans (mul_le_mul' le_rfl (MY l))
  have hz := hasSubst_of_constantCoeff_zero z0
  have Δ0 : ∀ l, constantCoeff (Δ l) = 0 := fun l => by
    rw [map_sub, hM, mm_zero yh0 yh0', em0 (constantCoeff_subst_eq_zero hz z0 (v0 l)), sub_zero]
  set zh : ι → Ser (α ⊕ (ι ⊕ ι)) := fun i => em (z i)
  have zh0 : ∀ i, constantCoeff (zh i) = 0 := fun i => em0 (z0 i)
  have emz : ∀ G : Ser ι, em (subst z G) = subst zh G := fun G => by rw [em, subst_comp_subst_apply hz hs_xl]; rfl
  have hZh : ∀ K : ι →₀ ℕ, nc (Ph P (q * Y)) (∏ i, zh i ^ K i) ≤ B * Wn ρ' K := fun K => by
    have : ∏ i, zh i ^ K i = em (∏ i, z i ^ K i) := by
      rw [← sb_mono hz, sb_apply, emz, ← sb_apply (hasSubst_of_constantCoeff_zero zh0), sb_mono]
    rw [this]; exact (nc_em P _ _).trans (hZ K)
  obtain ⟨η, η0, ηb, ηe⟩ := implicit hPq zh0 hρ' hρ s0 hs x0 x1 hZh v J hJ hV hc Δ Δ0 hΔ small
  have hzη : HasSubst (zh + η) := (hasSubst_of_constantCoeff_zero zh0).add (hasSubst_of_constantCoeff_zero η0)
  have key : (fun l => subst (zh + η) (v l)) = mm yh yh' := funext fun l => by
    rw [ηe, ← hM, ← emz]; simp only [Δ]; rw [add_sub_cancel]
  rw [hat, eh, SF_apply F yh0 yh0', ← key, ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero v0) hzη]
  refine (nc_mul hPq _ _).trans (mul_le_mul' ?_ ?_)
  · exact GG_bound hPq yh0 yh0' (fun i => bd qY (Sum.inl i)) (fun i => bd qY (Sum.inr i)) hr
  · exact taylor_zero hPq hρ' hρ s0 hs x0 x1 hZh ηb hzη _
end lift
end Treschev.N
#print axioms Treschev.N.lift_S
