import Treschev.Prop2
set_option linter.deprecated false

/-! Stability tools for the passage to the next step: implicit function in ℓ¹, weighted sums, one-variable Taylor. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-! ### Truncation by total degree and the implicit function -/
noncomputable def trd (n : ℕ) (F : DS) : DS := mult (fun p => if p.1 + p.2 < n then 1 else 0) F
theorem trd_le (r : ℝ) (n F) : nm r (trd n F) ≤ nm r F := nm_mult_le r _ _ fun p => by split_ifs <;> simp
theorem trd_ord (n F) : Ord n (F - trd n F) := fun p hp => by
  rw [cf_sub, trd, cf_mult, if_pos hp, one_mul, sub_self]
theorem trd_congr {n} {F G : DS} (h : Ord n (F - G)) : trd n F = trd n G := ext_cf fun p => by
  simp only [trd, cf_mult]; split_ifs with hp
  · have := h p hp; rw [cf_sub, sub_eq_zero] at this; rw [this]
  · simp
theorem nm_of_trd (r : ℝ) (F : DS) (c : ℝ≥0∞) (h : ∀ n, nm r (trd n F) ≤ c) : nm r F ≤ c := by
  refine nm_of_tr r F c fun M => ?_
  have : tr M F = tr M (trd (2 * M) F) := ext_cf fun p => by
    simp only [tr, cf_ofCf, trd, cf_mult]
    split_ifs with h1 h2
    · simp
    · omega
    · rfl
  rw [this]; exact (tr_le r _ _).trans (h _)

theorem quad_ord {V : PowerSeries ℂ} {ζ μ ν : DS} (hζ : Ord 1 ζ) (hμ : Ord 1 μ) (hν : Ord 1 ν) {n : ℕ} (h : Ord n (μ - ν)) :
    Ord (n + 1) ((comp V (ζ + μ) - comp (dd V) ζ * μ) - (comp V (ζ + ν) - comp (dd V) ζ * ν)) := by
  have t0 : ∀ η, tay V ζ η 0 = comp V ζ := fun η => by simp [tay, K_one]
  have t1 : ∀ η, tay V ζ η 1 = comp (dd V) ζ * η := fun η => by simp [tay, K_one]
  have e : ∀ η, Ord 1 η → Ord (n + 1) (comp V (ζ + η) - comp (dd V) ζ * η - (∑ k ∈ range (n + 1), tay V ζ η (k + 2) + comp V ζ)) :=
    fun η hη => by
      have := (taylor hζ hη V (n + 1 + 2)).mono (show n + 1 ≤ n + 1 + 2 by omega)
      rw [sum_range_succ', sum_range_succ', t0, show (0 : ℕ) + 1 = 1 from rfl, t1] at this
      convert this using 1; ring
  refine ((e μ hμ).trans ?_).trans (e ν hν).symm
  rw [add_sub_add_right_eq_sub, ← sum_sub_distrib]
  refine Ord.sum _ _ fun k _ => ?_
  rw [tay, tay, ← mul_sub]
  exact ((Ord.pow_sub hμ hν h (k + 1)).mono (by omega)).mull _

/-- **Implicit function in ℓ¹.** If V(ζ') = M and V(ζ) is close to M then ζ' is close to ζ. No contraction is needed:
the linear part is inverted exactly, and the quadratic part is absorbed by induction on the degree. -/
theorem implicit_bound {r A R y α β : ℝ} {V : PowerSeries ℂ} {ζ ζ' I M : DS} (hζ : Ord 1 ζ) (hζ' : Ord 1 ζ')
    (hI : comp (dd V) ζ * I = 1) (hβ : 0 ≤ β) (nI : nm r I ≤ ENNReal.ofReal β) (hM : comp V ζ' = M) (hα : 0 ≤ α)
    (ha : nm r (M - comp V ζ) ≤ ENNReal.ofReal α) (hA : 0 ≤ A) (hR : 0 < R) (hT : Tay r A R V ζ) (hy : 0 ≤ y)
    (hy2 : y ≤ R / 2) (h1 : β * α ≤ y / 2) (h2 : β * (2 * A * (y / R) ^ 2) ≤ y / 2) :
    nm r (ζ' - ζ) ≤ ENNReal.ofReal y := by
  set η := ζ' - ζ with hη
  have oη : Ord 1 η := hζ'.sub hζ
  have ot : ∀ n, Ord 1 (trd n η) := fun n => oη.mult _
  have fix : η = I * (M - comp V ζ) - I * (comp V (ζ + η) - comp V ζ - comp (dd V) ζ * η) := by
    rw [show ζ + η = ζ' by rw [hη]; ring, hM]; linear_combination (-η) * hI
  refine nm_of_trd r _ _ fun n => ?_
  induction n with
  | zero =>
    have : trd 0 η = 0 := ext_cf fun p => by simp [trd]
    rw [this]; simp [nm]
  | succ n ih =>
    set ν := trd n η
    have o : Ord (n + 1) (η - (I * (M - comp V ζ) - I * (comp V (ζ + ν) - comp V ζ - comp (dd V) ζ * ν))) := by
      have q := (quad_ord (V := V) hζ (ot n) oη (trd_ord n η).symm).mull I
      have e : η - (I * (M - comp V ζ) - I * (comp V (ζ + ν) - comp V ζ - comp (dd V) ζ * ν)) =
          I * ((comp V (ζ + ν) - comp (dd V) ζ * ν) - (comp V (ζ + η) - comp (dd V) ζ * η)) := by
        linear_combination fix
      rw [e]; exact q
    rw [trd_congr o]
    refine (trd_le r _ _).trans ?_
    have q := (rem_bounds hζ (ot n) hA hR hT hy ih hy2 le_rfl).2
    exact (bsub (bmul nI ha hβ) (bmul nI q hβ) (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal (by linarith))

/-! ### Weighted sums from Lemma 1 -/
theorem anti_le (k : ℕ) (f : ℕ × ℕ → ℝ≥0∞) : ∑' N, ∑ p ∈ antidiagonal (N + k), f p ≤ ∑' p, f p := by
  have h2 := (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq f
  have h3 := ENNReal.tsum_sigma (β := fun N : ℕ => {x // x ∈ antidiagonal N}) (fun (_ : ℕ) p => f p.1)
  have h4 : ∑' N, ∑ p ∈ antidiagonal N, f p = ∑' p, f p := by
    rw [← h2]; refine Eq.trans ?_ h3.symm
    refine tsum_congr fun N => ?_
    rw [tsum_fintype]; exact (Finset.sum_coe_sort (antidiagonal N) f).symm
  rw [← h4]
  exact ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective k) (fun N => ∑ p ∈ antidiagonal N, f p)

noncomputable def wz (r : ℝ) (F : DS) : ℝ≥0∞ :=
  ∑' N : ℕ, ∑ p ∈ antidiagonal (N + 2), ‖cf F p‖ₑ * ENNReal.ofReal (r ^ (N + 1) * ((N : ℝ) + 3) ^ 3)
noncomputable def we (r : ℝ) (F : DS) : ℝ≥0∞ :=
  ∑' N : ℕ, ∑ p ∈ antidiagonal (N + 1), ‖cf F p‖ₑ * ENNReal.ofReal (r ^ (N + 1) * ((N : ℝ) + 2) ^ 3)

theorem wz_tri (r F G) : wz r F ≤ wz r G + wz r (F - G) := by
  unfold wz; rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun N => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← add_mul]; gcongr
  rw [cf_sub]; calc ‖cf F p‖ₑ = ‖cf G p + (cf F p - cf G p)‖ₑ := by rw [add_sub_cancel]
    _ ≤ _ := enorm_add_le _ _
theorem we_tri (r F G) : we r F ≤ we r G + we r (F - G) := by
  unfold we; rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun N => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← add_mul]; gcongr
  rw [cf_sub]; calc ‖cf F p‖ₑ = ‖cf G p + (cf F p - cf G p)‖ₑ := by rw [add_sub_cancel]
    _ ≤ _ := enorm_add_le _ _
theorem wz_mono {r s : ℝ} (hs : 0 ≤ s) (h : s ≤ r) (F) : wz s F ≤ wz r F :=
  ENNReal.tsum_le_tsum fun N => sum_le_sum fun p _ => by gcongr
theorem we_mono {r s : ℝ} (hs : 0 ≤ s) (h : s ≤ r) (F) : we s F ≤ we r F :=
  ENNReal.tsum_le_tsum fun N => sum_le_sum fun p _ => by gcongr

theorem cube_exp (x δ : ℝ) (hx : 0 ≤ x) (hδ : 0 < δ) : x ^ 3 * Real.exp (-(δ * x)) ≤ 27 / δ ^ 3 := by
  have := rpow_exp x δ 3 hx hδ (by norm_num)
  have e : ∀ t : ℝ, t ^ (3 : ℝ) = t ^ 3 := fun t => by exact_mod_cast Real.rpow_natCast t 3
  rw [e, e, div_pow] at this; norm_num at this ⊢; exact this

theorem wz_nm {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (F) :
    wz (r * Real.exp (-δ)) F ≤ ENNReal.ofReal (243 / (r * δ ^ 3)) * nm r F := by
  unfold nm; rw [← ENNReal.tsum_mul_left]
  refine le_trans (ENNReal.tsum_le_tsum fun N => sum_le_sum fun p hp => ?_) (anti_le 2 _)
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [hp, mul_left_comm, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
  have c := cube_exp ((N : ℝ) + 3) δ (by positivity) hδ
  have e : Real.exp (-δ) ^ (N + 1) = Real.exp δ * Real.exp δ * Real.exp (-(δ * ((N : ℝ) + 3))) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have e3 : Real.exp δ ≤ 3 := (Real.exp_le_exp.mpr hδ1).trans (by linarith [Real.exp_one_lt_d9])
  rw [mul_pow, e]
  calc _ = r ^ (N + 1) * (Real.exp δ * Real.exp δ) * (((N : ℝ) + 3) ^ 3 * Real.exp (-(δ * ((N : ℝ) + 3)))) := by ring
    _ ≤ r ^ (N + 1) * (3 * 3) * (27 / δ ^ 3) := by gcongr
    _ = _ := by rw [show N + 2 = (N + 1) + 1 by ring, pow_succ r (N + 1)]; field_simp; norm_num
theorem we_nm {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (F) :
    we (r * Real.exp (-δ)) F ≤ ENNReal.ofReal (81 / δ ^ 3) * nm r F := by
  unfold nm; rw [← ENNReal.tsum_mul_left]
  refine le_trans (ENNReal.tsum_le_tsum fun N => sum_le_sum fun p hp => ?_) (anti_le 1 _)
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [hp, mul_left_comm, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
  have c := cube_exp ((N : ℝ) + 2) δ (by positivity) hδ
  have e : Real.exp (-δ) ^ (N + 1) = Real.exp δ * Real.exp (-(δ * ((N : ℝ) + 2))) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have e3 : Real.exp δ ≤ 3 := (Real.exp_le_exp.mpr hδ1).trans (by linarith [Real.exp_one_lt_d9])
  rw [mul_pow, e]
  calc _ = r ^ (N + 1) * Real.exp δ * (((N : ℝ) + 2) ^ 3 * Real.exp (-(δ * ((N : ℝ) + 2)))) := by ring
    _ ≤ r ^ (N + 1) * 3 * (27 / δ ^ 3) := by gcongr
    _ = _ := by ring

/-! ### Diagonal restriction and one-variable composition -/
noncomputable def dgs (F : DS) : PowerSeries ℂ := PowerSeries.mk fun N => ∑ p ∈ antidiagonal N, cf F p
theorem n1_dgs (r : ℝ) (F) : n1 r (dgs F) ≤ nm r F := by
  unfold n1 nm
  refine le_trans (ENNReal.tsum_le_tsum fun N => ?_) (anti_le 0 _)
  rw [dgs, coeff_mk]
  refine (mul_le_mul' (enorm_sum_le _ _) le_rfl).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun p hp => by rw [HasAntidiagonal.mem_antidiagonal.mp hp]

theorem comp_X {G : DS} (hG : Ord 1 G) : comp X G = G := by
  refine (comp_uniq hG X fun D => ?_).symm
  intro p hp
  rw [cf_sub, cf_part, sub_eq_zero]
  rcases Nat.lt_or_ge 1 D with h | h
  · rw [sum_eq_single 1 (fun i _ hi => by rw [coeff_X, if_neg hi, zero_mul]) (fun hh => absurd (mem_range.mpr h) hh)]
    simp
  · have p0 : p.1 + p.2 < 1 := by omega
    rw [hG p p0]; symm
    refine sum_eq_zero fun i hi => ?_
    have : i ≠ 1 := by have := mem_range.mp hi; omega
    rw [coeff_X, if_neg this, zero_mul]

theorem emb_ord {g : PowerSeries ℂ} (h : coeff 0 g = 0) : Ord 1 (emb g) := fun p hp => by
  rw [cf_emb]; split_ifs
  · rw [show p.1 = 0 by omega, h]
  · rfl
theorem comp_emb (c g : PowerSeries ℂ) (h : coeff 0 g = 0) : comp c (emb g) = emb (PowerSeries.subst g c) := by
  have oX : Ord 1 (emb X) := emb_ord (by simp)
  have e : ∀ f : PowerSeries ℂ, comp f (emb X) = emb f := fun f => ext_cf fun p => by
    have xp : ∀ i, cf (emb X ^ i) p = if p = (i, 0) then 1 else 0 := fun i => by
      rw [← map_pow, cf_emb, coeff_X_pow]; rcases p with ⟨a, b⟩
      simp only [Prod.mk.injEq]; split_ifs <;> simp_all
    rw [comp, cf_ofCf, cf_emb]
    simp only [xp]
    rcases p with ⟨a, b⟩
    simp only [Prod.mk.injEq]
    split_ifs with hb
    · rw [sum_eq_single a (fun i _ hi => by rw [if_neg (by rintro ⟨h, _⟩; exact hi h.symm), mul_zero])
        (fun hh => absurd (mem_range.mpr (by omega)) hh)]
      simp [hb]
    · exact sum_eq_zero fun i _ => by rw [if_neg (by rintro ⟨_, h⟩; exact hb h), mul_zero]
  rw [← e g, ← comp_subst oX c g h, e]

/-- one-variable stability: q∘(v+w) against q∘v. -/
theorem subst_stable {r δ B y : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (q v w : PowerSeries ℂ) (hv : coeff 0 v = 0)
    (hw : coeff 0 w = 0) (hv' : n1 r (dd v - 1) ≤ ENNReal.ofReal (1 / 2)) (hB : 0 ≤ B)
    (hq : n1 r (PowerSeries.subst v q) ≤ ENNReal.ofReal B) {s : ℝ} (hs : s ≤ r * Real.exp (-δ)) (hy : 0 ≤ y)
    (nw : n1 s w ≤ ENNReal.ofReal y) (hy2 : y ≤ r * δ / 54 / 2) :
    n1 s (PowerSeries.subst (v + w) q) ≤ ENNReal.ofReal (B + 2 * B * (y / (r * δ / 54))) := by
  have T : Tay s B (r * δ / 54) q (emb v) := fun k => by
    rw [comp_emb _ _ hv, ← n1_emb]
    refine (n1_mono hs _).trans ((iter_bound hr hδ hδ1 q v hv hv' k).trans ((mul_le_mul' le_rfl hq).trans (le_of_eq ?_)))
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [div_pow, div_pow]; field_simp
  have a := (rem_bounds (emb_ord hv) (emb_ord hw) hB (by positivity) T hy (by rw [← n1_emb]; exact nw) hy2 le_rfl).1
  rw [← map_add, comp_emb _ _ (by rw [map_add, hv, hw, add_zero])] at a
  have e : emb (PowerSeries.subst (v + w) q) = comp q (emb v) + (emb (PowerSeries.subst (v + w) q) - comp q (emb v)) := by ring
  rw [n1_emb, e]
  exact badd T.zero a hB (by positivity)

/-- order of vanishing of increments -/
theorem comp_incr_ord {c : PowerSeries ℂ} {G η : DS} (hG : Ord 1 G) (hη1 : Ord 1 η) {n : ℕ} (hη : Ord n η) :
    Ord n (comp c (G + η) - comp c G) := by
  have := (taylor hG hη1 c (n + 1)).mono (show n ≤ n + 1 by omega)
  rw [sum_range_succ', show tay c G η 0 = comp c G by simp [tay, K_one]] at this
  have o : Ord n (∑ k ∈ range n, tay c G η (k + 1)) := Ord.sum _ _ fun k _ => by
    rw [tay, pow_succ, ← mul_assoc]; exact hη.mull _
  have := this.add o
  convert this using 1; ring

end Treschev
