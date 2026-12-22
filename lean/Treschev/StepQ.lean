import Treschev.StepE
import Treschev.OneVar
set_option linter.deprecated false

/-! Proposition 2, part II: the correction of q, from Lemma 1, without loss of radius. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

theorem sum_double (f : ℕ → DS) (n : ℕ) : ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

theorem nm_ww {r : ℝ} : nm r ww ≤ ENNReal.ofReal r := by
  have c : ∀ p : ℕ × ℕ, cf ww p = if p = (0, 1) then 1 else 0 := fun p => by
    rcases p with ⟨a, b⟩
    by_cases h : a = 0 <;> by_cases h' : b = 1 <;> simp [ww, cf, PowerSeries.coeff_C, PowerSeries.coeff_X, h, h']
  unfold nm
  rw [tsum_eq_single (0, 1) (fun p h => by rw [c, if_neg h]; simp), c, if_pos rfl]; simp

theorem diag_sum_le (r : ℝ) (F : DS) (n : ℕ) :
    ∑ m ∈ range n, ‖cf F (m, m)‖ₑ * ENNReal.ofReal r ^ (2 * m) ≤ nm r F := by
  let d : ℕ ↪ ℕ × ℕ := ⟨fun m => (m, m), fun a b h => (Prod.mk.inj h).1⟩
  have := ENNReal.sum_le_tsum (f := fun p : ℕ × ℕ => ‖cf F p‖ₑ * ENNReal.ofReal r ^ (p.1 + p.2)) ((range n).map d)
  rw [sum_map] at this
  refine le_trans (le_of_eq (sum_congr rfl fun m _ => ?_)) this
  show _ = ‖cf F (m, m)‖ₑ * ENNReal.ofReal r ^ (m + m)
  rw [two_mul]

theorem p_inv (m : ℕ) (hm : 1 ≤ m) : 1 / (m * p m) ≤ 3 := by
  have a := p_lower m
  have p0 := p_pos m
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have s : √(1 + 4 * (m : ℝ)) ≤ 3 * m := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

variable {κ μ : ℂ} {q v : PowerSeries ℂ} {φ ζ : DS} {ρ ε e : ℝ}

/-- even series Σ f_n X^{2n} -/
noncomputable def evs (f : ℕ → ℂ) : PowerSeries ℂ := PowerSeries.mk fun i => if Even i then f (i / 2) else 0
theorem evs_even (f n) : coeff (2 * n) (evs f) = f n := by simp [evs]
theorem evs_odd (f n) : coeff (2 * n + 1) (evs f) = 0 := by
  rw [evs, coeff_mk, if_neg (by simp)]

theorem diag_comp {E : DS} (h : Adapted ζ E ρ ε) (hζ : Ord 1 ζ) (f : ℕ → ℂ) (j : ℕ) :
    cf (comp (evs f) ζ * E) (j, j) = ∑ n ∈ range (j + 1), P ζ E j n * f n := by
  have a := (comp_part hζ (evs f) (2 * (j + 1))).mulr E (j, j) (by simp only; omega)
  rw [sub_mul, cf_sub, sub_eq_zero] at a
  rw [a, part, sum_double, sum_mul, cf_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [evs_even, evs_odd, show K (0 : ℂ) = 0 by simp [K], zero_mul, add_zero, mul_assoc, cf_K_mul, P, mul_comm]

theorem subst_inv_facts (hv0 : coeff 0 v = 0) (hv1 : coeff 1 v = 1) : ∃ w : PowerSeries ℂ, coeff 0 w = 0 ∧
    (∀ F : PowerSeries ℂ, PowerSeries.subst v (PowerSeries.subst w F) = F) ∧ (∀ F : PowerSeries ℂ, PowerSeries.subst w (PowerSeries.subst v F) = F) := by
  have c : v.constantCoeff = 0 := by simpa using hv0
  have u : IsUnit (coeff 1 v) := by rw [hv1]; exact isUnit_one
  have hs : HasSubst v := HasSubst.of_constantCoeff_zero' c
  have hw := HasSubst.substInvOfIsUnit v u
  refine ⟨v.substInvOfIsUnit u, by simp, fun F => ?_, fun F => ?_⟩
  · rw [subst_comp_subst_apply hw hs, subst_substInvOfIsUnit_left v c u, X_subst]
  · rw [subst_comp_subst_apply hs hw, subst_substInvOfIsUnit_right v c u, X_subst]

theorem even_of_subst (hv0 : coeff 0 v = 0) (hv1 : coeff 1 v = 1) (hvo : ∀ i, Even i → coeff i v = 0)
    (d : PowerSeries ℂ) (hd : EvenQ (d.subst v)) : EvenQ d := by
  obtain ⟨w, _, _, inv⟩ := subst_inv_facts hv0 hv1
  have hs : HasSubst v := HasSubst.of_constantCoeff_zero' (by simpa using hv0)
  have hX : HasSubst ((-1 : ℂ) • (X : PowerSeries ℂ)) := HasSubst.smul_X' _
  have rv : rescale (-1 : ℂ) v = (-1 : ℂ) • v := by
    ext i; rw [coeff_rescale, map_smul, smul_eq_mul]
    rcases Nat.even_or_odd i with h | h
    · rw [hvo i h]; simp
    · rw [h.neg_one_pow]
  have rF : rescale (-1 : ℂ) (d.subst v) = d.subst v := by
    ext i; rw [coeff_rescale]
    rcases Nat.even_or_odd i with h | h
    · rw [h.neg_one_pow, one_mul]
    · rw [hd i h, mul_zero]
  have e : (rescale (-1 : ℂ) d).subst v = d.subst v := by
    conv_rhs => rw [← rF]
    rw [rescale_eq_subst, rescale_eq_subst, subst_comp_subst_apply hX hs, subst_comp_subst_apply hs hX]
    congr 1
    rw [← rescale_eq_subst, rv, subst_smul hs, subst_X hs]
  have e2 : rescale (-1 : ℂ) d = d := by rw [← inv (rescale (-1 : ℂ) d), e, inv]
  intro i hi
  have := congrArg (coeff i) e2
  rw [coeff_rescale, hi.neg_one_pow] at this
  have h2 : (2 : ℂ) * coeff i d = 0 := by linear_combination -this
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Proposition 2, part II.** There is an even Δq making the average ⟨S⟩ constant, and
‖Δq∘v‖_ρ ≤ 9ρ‖E‖_ρ, with the SAME ρ. -/
theorem q_step (h : Adapted ζ (CC μ φ) ρ ε) (hε : 400 * ε ≤ 1) (hμ : μ ≠ 0) (hφ : Ord 1 φ) (hζ : Ord 1 ζ)
    (hv0 : coeff 0 v = 0) (hv1 : coeff 1 v = 1) (hvo : ∀ i, Even i → coeff i v = 0) (hvζ : comp v ζ = mm κ μ φ)
    (nw : nm ρ (dw φ) ≤ ENNReal.ofReal (3 / 2)) (he : 0 ≤ e) (nE : nm ρ (EE κ μ q φ) ≤ ENNReal.ofReal e) :
    ∃ dq : PowerSeries ℂ, EvenQ dq ∧ (∀ j, 1 ≤ j → cf (Sf κ μ q φ + Sf κ μ dq φ) (j, j) = 0) ∧
      n1 ρ (dq.subst v) ≤ ENNReal.ofReal (9 * ρ * e) ∧
      ∀ n, Ord n (EE κ μ q φ) → ∀ i < n + 1, coeff i dq = 0 := by
  have ρ0 := h.rho_pos
  set g : ℕ → ℂ := fun j => if j = 0 then 0 else -cf (Sf κ μ q φ) (j, j) with hg
  obtain ⟨f, ⟨hf, hb⟩, -⟩ := lemma_one h hε g
  obtain ⟨w, w0, i1, i2⟩ := subst_inv_facts hv0 hv1
  set G := Dw φ * EE κ μ q φ with hG
  have avg : ∀ j, cf G (j, j) = j * cf (Sf κ μ q φ) (j, j) := fun j => average_E hμ hφ j
  have gb : ∀ m, ‖g m‖ / p m ≤ 3 * ‖cf G (m, m)‖ := fun m => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [hg, if_pos, norm_zero, zero_div]; positivity
    · have m0 : (0 : ℝ) < m := by exact_mod_cast hm
      have p0 := p_pos m
      simp only [hg, if_neg hm.ne', norm_neg]
      rw [avg, norm_mul, Complex.norm_natCast]
      have := p_inv m hm
      calc _ = 1 / (m * p m) * (m * ‖cf (Sf κ μ q φ) (m, m)‖) := by field_simp
        _ ≤ _ := by gcongr
  have nG : nm ρ G ≤ ENNReal.ofReal (3 / 2 * ρ * e) := by
    rw [hG, ← ww_dw]
    exact (bmul (bmul nm_ww nw ρ0.le) nE (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  have nF : n1 ρ (evs f) ≤ ENNReal.ofReal (9 * ρ * e) := by
    unfold n1
    refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    have s2 : ∀ (F : ℕ → ℝ≥0∞) n, ∑ i ∈ range (2 * n), F i = ∑ i ∈ range n, (F (2 * i) + F (2 * i + 1)) := fun F n => by
      induction n with
      | zero => simp
      | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring
    refine (sum_le_sum_of_subset (range_subset_range.mpr (show n ≤ 2 * n by omega))).trans ?_
    rw [s2]
    have t : ∀ m, ‖coeff (2 * m) (evs f)‖ₑ * ENNReal.ofReal ρ ^ (2 * m) + ‖coeff (2 * m + 1) (evs f)‖ₑ * ENNReal.ofReal ρ ^ (2 * m + 1)
        = ENNReal.ofReal (‖f m‖ * ρ ^ (2 * m)) := fun m => by
      rw [evs_even, evs_odd, enorm_zero, zero_mul, add_zero, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_pow ρ0.le, ofReal_norm]
    simp only [t]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity)]
    have b1 : ∑ m ∈ range n, ‖f m‖ * ρ ^ (2 * m) ≤ 6 * ∑ m ∈ range n, ‖cf G (m, m)‖ * ρ ^ (2 * m) := by
      refine (hb n).trans ?_
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun m _ => ?_
      have := mul_le_mul_of_nonneg_right (gb m) (by positivity : (0 : ℝ) ≤ ρ ^ (2 * m))
      calc _ = 2 * (‖g m‖ / p m * ρ ^ (2 * m)) := by ring
        _ ≤ 2 * (3 * ‖cf G (m, m)‖ * ρ ^ (2 * m)) := by linarith
        _ = _ := by ring
    have b2 : ENNReal.ofReal (∑ m ∈ range n, ‖cf G (m, m)‖ * ρ ^ (2 * m)) ≤ ENNReal.ofReal (3 / 2 * ρ * e) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity)]
      refine le_trans (le_of_eq (sum_congr rfl fun m _ => ?_)) ((diag_sum_le ρ G n).trans nG)
      rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_pow ρ0.le, ofReal_norm]
    have b3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp b2
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨PowerSeries.subst w (evs f), even_of_subst hv0 hv1 hvo _ ?_, fun j hj => ?_, by rwa [i1], fun n hn i hi => ?_⟩
  · rw [i1]; intro i hi; rw [evs, coeff_mk, if_neg (by simpa using hi)]
  · have : Sf κ μ (PowerSeries.subst w (evs f)) φ = comp (evs f) ζ * CC μ φ := by
      rw [Sf, QQ, ← hvζ, ← comp_subst hζ _ v hv0, i1]
    rw [this, cf_add, diag_comp h hζ, hf, hg]
    simp only [if_neg (show j ≠ 0 by omega)]; ring
  · have oG : Ord (n + 1) G := by
      have : Ord 1 (Dw φ) := hφ.mult _
      have := this.mul hn; rwa [add_comm] at this
    have g0 : ∀ m, 2 * m < n + 1 → g m = 0 := fun m hm => by
      by_cases h0 : m = 0
      · simp [hg, h0]
      · have := oG (m, m) (by simp only; omega)
        rw [avg] at this
        have m0 : (m : ℂ) ≠ 0 := by exact_mod_cast h0
        simp only [hg, if_neg h0, (mul_eq_zero.mp this).resolve_left m0, neg_zero]
    have f0 : ∀ m, 2 * m < n + 1 → f m = 0 := fun m hm => by
      have a := hb (m + 1)
      rw [sum_eq_zero (s := range (m + 1)) (f := fun n => ‖g n‖ * ρ ^ (2 * n) / p n)
        (fun i hi => by rw [g0 i (by have := mem_range.mp hi; omega)]; simp), mul_zero] at a
      have b := single_le_sum (f := fun n => ‖f n‖ * ρ ^ (2 * n)) (fun i _ => by positivity) (self_mem_range_succ m)
      have c : ‖f m‖ * ρ ^ (2 * m) ≤ 0 := b.trans a
      have r0 : 0 < ρ ^ (2 * m) := by positivity
      exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (f m)]) (norm_nonneg _))
    have hw : HasSubst w := HasSubst.of_constantCoeff_zero' (by simpa using w0)
    have dF : (X : PowerSeries ℂ) ^ (n + 1) ∣ evs f := X_pow_dvd_iff.mpr fun m hm => by
      rw [evs, coeff_mk]; split_ifs with hh
      · exact f0 _ (by omega)
      · rfl
    obtain ⟨H, hH⟩ := dF
    have : (X : PowerSeries ℂ) ^ (n + 1) ∣ (PowerSeries.subst w (evs f)) := by
      rw [hH, subst_mul hw, subst_pow hw, subst_X hw]
      exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simpa using w0)) _) _
    exact X_pow_dvd_iff.mp this i hi

end Treschev
