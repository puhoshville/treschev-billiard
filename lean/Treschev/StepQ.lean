import Treschev.StepE
import Treschev.StepT
import Treschev.Average
import Treschev.Powers
set_option linter.deprecated false

/-! The Newton step: correction of the table. -/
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
    have := cf_wpow 1 (a, b); rw [pow_one] at this; rw [this]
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
/-- even series Σ f_n X^{2n} -/
noncomputable def evs (f : ℕ → ℂ) : PowerSeries ℂ := PowerSeries.mk fun i => if Even i then f (i / 2) else 0
theorem evs_even (f n) : coeff (2 * n) (evs f) = f n := by simp [evs]
theorem evs_odd (f n) : coeff (2 * n + 1) (evs f) = 0 := by
  rw [evs, coeff_mk, if_neg (by simp)]

variable {κ μ : ℂ} {q : PowerSeries ℂ} {φ : DS} {r β e : ℝ}

/-- The average of f(m²)·e through the matrix P. -/
theorem diag_comp {m E : DS} (h : Adapted m E r β) (a : ℕ → ℂ) (j : ℕ) :
    cf (comp (evs a) m * E) (j, j) = ∑ n ∈ range (j + 1), P m E j n * a n := by
  have b := (comp_part h.mord (evs a) (2 * (j + 1))).mulr E (j, j) (by simp only; omega)
  rw [sub_mul, cf_sub, sub_eq_zero] at b
  rw [b, part, sum_double, sum_mul, cf_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [evs_even, evs_odd, show K (0 : ℂ) = 0 by simp [K], zero_mul, add_zero, mul_assoc, cf_K_mul, P, mul_comm]

/-- The numbers n p_n do not decrease, and p_1 = 1/2. -/
theorem p_inv {n : ℕ} (hn : 1 ≤ n) : 1 / p n ≤ 2 * n := by
  have a : 1 / 2 ≤ n * p n := by
    induction n, hn using Nat.le_induction with
    | base => have a := p_diff 0; have b : p 0 = 1 := by simp [p]
              rw [b] at a; norm_num at a ⊢; linarith
    | succ n hn ih =>
      have a := p_diff n
      have b : p (n + 1) = p n - p n / (2 * n + 2) := by linarith
      have c : ((n + 1 : ℕ) : ℝ) * p (n + 1) = n * p n + p n / 2 := by rw [b]; push_cast; field_simp; ring
      rw [c]; linarith [p_pos n]
  rw [div_le_iff₀ (p_pos n)]; linarith

theorem n1_evs (hr : 0 ≤ r) {a : ℕ → ℂ} {x : ℝ} (h : ∀ J, ∑ n ∈ range J, ‖a n‖ * r ^ (2 * n) ≤ x) :
    n1 r (evs a) ≤ ENNReal.ofReal x := by
  have s2 : ∀ (F : ℕ → ℝ≥0∞) n, ∑ i ∈ range (2 * n), F i = ∑ i ∈ range n, (F (2 * i) + F (2 * i + 1)) := fun F n => by
    induction n with
    | zero => simp
    | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring
  unfold n1
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  refine (sum_le_sum_of_subset (range_subset_range.mpr (show n ≤ 2 * n by omega))).trans ?_
  rw [s2]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (h n))
  rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity)]
  refine sum_congr rfl fun m _ => ?_
  rw [evs_even, evs_odd, enorm_zero, zero_mul, add_zero, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_pow hr, ofReal_norm]

/-- **Correction of the table.** An even Δq = O₄ makes the average ⟨Σ⟩ constant, and ‖Δq‖_r ≤ 8r‖E‖_r with the same r. -/
theorem q_step (h : Adapted (mm κ μ φ) (CC μ φ) r β) (μ0 : μ ≠ 0) (hφ : Ord 1 φ)
    (nw : nm r (dw φ) ≤ ENNReal.ofReal 2) (he : 0 ≤ e) (nE : nm r (EE κ μ q φ) ≤ ENNReal.ofReal e) (oE : Ord 3 (EE κ μ q φ)) :
    ∃ dq : PowerSeries ℂ, EvenQ dq ∧ (∀ i < 4, coeff i dq = 0) ∧
      (∀ j, 1 ≤ j → cf (Sf κ μ (q + dq) φ) (j, j) = 0) ∧ n1 r dq ≤ ENNReal.ofReal (8 * r * e) := by
  have r0 := h.rpos
  set g : ℕ → ℂ := fun j => if j = 0 then 0 else -cf (Sf κ μ q φ) (j, j) with hg
  obtain ⟨a, ha, -⟩ := average_inv h g
  set G := Dw φ * EE κ μ q φ with hG
  have avg : ∀ j, cf G (j, j) = j * cf (Sf κ μ q φ) (j, j) := fun j => average_E μ0 hφ j
  have oG : Ord 4 G := by
    have : Ord 1 (Dw φ) := hφ.mult _
    exact this.mul oE
  have g0 : ∀ j < 2, g j = 0 := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · simp [hg]
    · have := oG (j, j) (by simp only; omega)
      rw [avg] at this
      simp only [hg, if_neg h0.ne', (mul_eq_zero.mp this).resolve_left (by exact_mod_cast h0.ne'), neg_zero]
  have a0 := average_order h ha g0
  have gb : ∀ n, ‖g n‖ * r ^ (2 * n) / p n ≤ 2 * (‖cf G (n, n)‖ * r ^ (2 * n)) := fun n => by
    have pn := p_pos n
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · simp only [hg, if_pos, norm_zero, zero_mul, zero_div]; positivity
    · simp only [hg, if_neg h0.ne', norm_neg]
      rw [avg, norm_mul, Complex.norm_natCast]
      calc _ = 1 / p n * (‖cf (Sf κ μ q φ) (n, n)‖ * r ^ (2 * n)) := by ring
        _ ≤ 2 * n * (‖cf (Sf κ μ q φ) (n, n)‖ * r ^ (2 * n)) := by gcongr; exact p_inv h0
        _ = _ := by ring
  have nG : nm r G ≤ ENNReal.ofReal (2 * r * e) := by
    rw [hG, ← ww_dw]
    exact (bmul (bmul nm_ww nw r0.le) nE (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  have sG : ∀ J, ∑ n ∈ range J, ‖cf G (n, n)‖ * r ^ (2 * n) ≤ 2 * r * e := fun J => by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity)]
    refine le_trans (le_of_eq (sum_congr rfl fun m _ => ?_)) ((diag_sum_le r G J).trans nG)
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_pow r0.le, ofReal_norm]
  refine ⟨evs a, fun i hi => ?_, fun i hi => ?_, fun j hj => ?_, n1_evs r0.le fun J => ?_⟩
  · rw [evs, coeff_mk, if_neg (by simpa using hi)]
  · rw [evs, coeff_mk]; split_ifs
    · exact a0 _ (by omega)
    · rfl
  · have : Sf κ μ (evs a) φ = comp (evs a) (mm κ μ φ) * CC μ φ := rfl
    rw [Sf_add_q hφ, this, cf_add, diag_comp h, ha, hg]
    simp only [if_neg (show j ≠ 0 by omega)]; ring
  · refine (average_bound h ha J).trans ?_
    have := sum_le_sum fun n (_ : n ∈ range J) => gb n
    rw [← mul_sum] at this
    linarith [sG J]

/-- Loss of radius: (i+1) e^{-iδ} ≤ 1/δ and (i+1)² e^{-iδ} ≤ 4/δ². -/
theorem lin_loss {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (i : ℕ) : ((i : ℝ) + 1) * Real.exp (-δ) ^ i ≤ 1 / δ := by
  rw [le_div_iff₀ hδ, ← Real.exp_nat_mul]
  have a := Real.add_one_le_exp (δ * ((i : ℝ) + 1) - 1)
  calc _ = (δ * ((i : ℝ) + 1) - 1 + 1) * Real.exp (i * -δ) := by ring
    _ ≤ Real.exp (δ * ((i : ℝ) + 1) - 1) * Real.exp (i * -δ) := by gcongr
    _ = Real.exp (δ - 1) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
theorem sq_loss {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (i : ℕ) : ((i : ℝ) + 1) ^ 2 * Real.exp (-δ) ^ i ≤ 4 / δ ^ 2 := by
  have a := lin_loss (half_pos hδ) (by linarith) i
  have e : Real.exp (-δ) = Real.exp (-(δ / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc _ = (((i : ℝ) + 1) * Real.exp (-(δ / 2)) ^ i) ^ 2 := by rw [e]; ring
    _ ≤ (1 / (δ / 2)) ^ 2 := by gcongr
    _ = _ := by field_simp; norm_num

/-- ‖g(m)‖ and ‖g'(m)‖ on a smaller radius. -/
theorem comp_loss {m E : DS} (h : Adapted m E r β) {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {g : PowerSeries ℂ}
    (ng : n1 r g ≤ ENNReal.ofReal x) :
    nm (r * Real.exp (-δ)) (comp g m) ≤ ENNReal.ofReal (2 / δ * x) ∧
    nm (r * Real.exp (-δ)) (comp (dd g) m) ≤ ENNReal.ofReal (8 / (r * δ ^ 2) * x) := by
  have r0 := h.rpos
  have hs := h.mono (s := r * Real.exp (-δ)) (by positivity) (mul_le_of_le_one_right r0.le (Real.exp_le_one_iff.mpr (by linarith)))
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  constructor
  · refine (comp_nm hs g).trans (le_trans ?_ (mul_le_mul' le_rfl ng))
    rw [n1, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [mul_left_comm, ← ENNReal.ofReal_pow r0.le, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    calc _ = 2 * (((i : ℝ) + 1) * Real.exp (-δ) ^ i) * r ^ i := by rw [mul_pow]; ring
      _ ≤ 2 * (1 / δ) * r ^ i := by gcongr; exact lin_loss hδ hδ1 i
      _ = _ := by ring
  · refine (comp_nm hs (dd g)).trans (le_trans ?_ (mul_le_mul' le_rfl ng))
    refine le_trans ?_ (mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1) _))
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    have c : ‖(i : ℂ) + 1‖ₑ = ENNReal.ofReal ((i : ℝ) + 1) := by
      rw [← ofReal_norm]; congr 1; exact_mod_cast Complex.norm_natCast (i + 1)
    rw [coeff_dd, enorm_mul, c, mul_assoc, mul_left_comm (ENNReal.ofReal (8 / _)), ← ENNReal.ofReal_pow r0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    calc _ = 2 * (((i : ℝ) + 1) ^ 2 * Real.exp (-δ) ^ i) * r ^ i := by rw [mul_pow]; ring
      _ ≤ 2 * (4 / δ ^ 2) * r ^ i := by gcongr; exact sq_loss hδ hδ1 i
      _ = _ := by field_simp; ring

/-- The part of the error produced by Δq. -/
theorem EE_dq (h : Adapted (mm κ μ φ) (CC μ φ) r β) (hμ : ‖μ‖ = 1) (hφ : Ord 1 φ) (hr1 : r ≤ 1)
    (nd : nm r (dm μ φ) ≤ ENNReal.ofReal 1) {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 ≤ x) {dq : PowerSeries ℂ}
    (nq : n1 r dq ≤ ENNReal.ofReal x) :
    nm (r * Real.exp (-δ)) (EE κ μ dq φ) ≤ ENNReal.ofReal (40 * (‖κ‖ + 1) * (x / (r * δ ^ 2))) := by
  have r0 := h.rpos
  have hi : ‖μ⁻¹‖ = 1 := by rw [norm_inv, hμ, inv_one]
  have nd' := (nm_mono r (mul_le_of_le_one_right r0.le (Real.exp_le_one_iff.mpr (show -δ ≤ 0 by linarith))) (dm μ φ)).trans nd
  have c := (tay_exp (dm_ord hφ) nd' _ cos_coef).zero
  have s := (tay_exp (dm_ord hφ) nd' _ sin_coef).zero
  obtain ⟨q0, q1⟩ := comp_loss h hδ hδ1 nq
  have t1 := bmul (bmul (kb (κ := κ)) q1 (by positivity)) c (by positivity)
  have t2 := bmul (bmul lb q0 (by positivity)) s (by positivity)
  have ya := bsub t1 t2 (by positivity) (by positivity)
  have yb := badd t1 t2 (by positivity) (by positivity)
  refine (badd ((nm_rot _ hμ _).trans ya) ((nm_rot _ hi _).trans yb) (by positivity) (by positivity)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have k0 := norm_nonneg κ
  have z0 : 0 ≤ x / (r * δ ^ 2) := by positivity
  have z1 : x / δ ≤ x / (r * δ ^ 2) := by
    refine div_le_div_of_nonneg_left hx (by positivity) ?_
    calc r * δ ^ 2 = (r * δ) * δ := by ring
      _ ≤ 1 * δ := by gcongr; nlinarith
      _ = δ := one_mul δ
  calc _ = 24 * ‖κ‖ * (x / (r * δ ^ 2)) + 6 * (x / δ) := by ring
    _ ≤ _ := by nlinarith [mul_nonneg k0 z0]

end Treschev
