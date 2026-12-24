import Treschev.Comp
set_option linter.deprecated false

/-! One-variable series as double series, their norms, and restriction to the diagonal. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-- one-variable series as a double series -/
noncomputable def emb : PowerSeries ℂ →+* DS := (PowerSeries.substAlgHom (R := ℂ) (S := ℂ) (HasSubst.X (0 : Fin 2))).toRingHom
theorem cf_emb (g) (p : ℕ × ℕ) : cf (emb g) p = if p.2 = 0 then coeff p.1 g else 0 := by
  have o : Ord 1 zz := fun q hq => by
    have := cf_Xpow 1 q; rw [pow_one] at this
    rw [this, if_neg]; rintro rfl; simp at hq
  have e : emb g = comp g zz := congrFun (PowerSeries.coe_substAlgHom (HasSubst.X (0 : Fin 2))) g
  rw [e, cf_comp o]
  simp only [cf_Xpow]
  split_ifs with h
  · rw [sum_eq_single p.1 (fun b _ hb => by rw [if_neg (by rintro rfl; exact hb rfl), mul_zero])
      (fun hh => absurd (mem_range.mpr (by omega)) hh), if_pos (show p = (p.1, 0) from Prod.ext rfl h), mul_one]
  · exact sum_eq_zero fun b _ => by rw [if_neg (by rintro rfl; exact h rfl), mul_zero]
noncomputable def n1 (r : ℝ) (g : PowerSeries ℂ) : ℝ≥0∞ := ∑' i, ‖coeff i g‖ₑ * ENNReal.ofReal r ^ i
theorem n1_emb (r g) : n1 r g = nm r (emb g) := by
  rw [nm_iter]; unfold n1
  refine tsum_congr fun j => ?_
  rw [tsum_eq_single 0 (fun k hk => by rw [cf_emb, if_neg hk]; simp)]
  rw [cf_emb, if_pos rfl]; simp
theorem n1_mul (r a b) : n1 r (a * b) ≤ n1 r a * n1 r b := by
  rw [n1_emb, n1_emb, n1_emb, map_mul]; exact nm_mul r _ _
theorem n1_mono {r s : ℝ} (h : s ≤ r) (g) : n1 s g ≤ n1 r g := by rw [n1_emb, n1_emb]; exact nm_mono r h _
theorem emb_dd (g) : emb (dd g) = dz (emb g) := ext_cf fun p => by
  rw [cf_emb, dz, cf_ofCf, cf_emb, coeff_dd]; split_ifs <;> simp [mul_comm]
theorem n1_dd {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (g) :
    n1 (r * Real.exp (-δ)) (dd g) ≤ ENNReal.ofReal (3 / (r * δ)) * n1 r g := by
  rw [n1_emb, n1_emb, emb_dd]; exact dz_bound r _ δ hr hδ hδ1

theorem anti_le (k : ℕ) (f : ℕ × ℕ → ℝ≥0∞) : ∑' N, ∑ p ∈ antidiagonal (N + k), f p ≤ ∑' p, f p := by
  have h2 := (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq f
  have h3 := ENNReal.tsum_sigma (β := fun N : ℕ => {x // x ∈ antidiagonal N}) (fun (_ : ℕ) p => f p.1)
  have h4 : ∑' N, ∑ p ∈ antidiagonal N, f p = ∑' p, f p := by
    rw [← h2]; refine Eq.trans ?_ h3.symm
    refine tsum_congr fun N => ?_
    rw [tsum_fintype]; exact (Finset.sum_coe_sort (antidiagonal N) f).symm
  rw [← h4]
  exact ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective k) (fun N => ∑ p ∈ antidiagonal N, f p)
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
    rw [cf_comp oX, cf_emb]
    simp only [xp]
    rcases p with ⟨a, b⟩
    simp only [Prod.mk.injEq]
    split_ifs with hb
    · rw [sum_eq_single a (fun i _ hi => by rw [if_neg (by rintro ⟨h, _⟩; exact hi h.symm), mul_zero])
        (fun hh => absurd (mem_range.mpr (by omega)) hh)]
      simp [hb]
    · exact sum_eq_zero fun i _ => by rw [if_neg (by rintro ⟨_, h⟩; exact hb h), mul_zero]
  rw [← e g, ← comp_subst oX c g h, e]
/-- order of vanishing of increments -/
theorem comp_incr_ord {c : PowerSeries ℂ} {G η : DS} (hG : Ord 1 G) (hη1 : Ord 1 η) {n : ℕ} (hη : Ord n η) :
    Ord n (comp c (G + η) - comp c G) := by
  have := (taylor hG hη1 c (n + 1)).mono (show n ≤ n + 1 by omega)
  rw [sum_range_succ', show tay c G η 0 = comp c G by simp [tay, K_one]] at this
  have o : Ord n (∑ k ∈ range n, tay c G η (k + 1)) := Ord.sum _ _ fun k _ => by
    rw [tay, pow_succ, ← mul_assoc]; exact hη.mull _
  have := this.add o
  convert this using 1; ring
theorem dd_add (a b : PowerSeries ℂ) : dd (a + b) = dd a + dd b := by unfold dd; exact map_add _ _ _

/-- F(x,x) has norm at most that of F. -/
theorem n1_diag (r : ℝ) (F : DS) : n1 r (Phi 1 1 F) ≤ nm r F := by
  unfold n1 nm
  refine le_trans (ENNReal.tsum_le_tsum fun N => ?_) (anti_le 0 _)
  rw [coeff_diag]
  refine (mul_le_mul' (enorm_sum_le _ _) le_rfl).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun p hp => by rw [HasAntidiagonal.mem_antidiagonal.mp hp]

end Treschev
