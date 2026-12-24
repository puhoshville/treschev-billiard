import Treschev.OneVar
set_option linter.deprecated false

/-! The norm with the weight (j+k+1)⁵. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

theorem scale {s r : ℝ} (hs : 0 ≤ s) (h : s ≤ r) (hr : 0 < r) {k n : ℕ} (hk : k ≤ n) :
    ENNReal.ofReal s ^ n ≤ ENNReal.ofReal ((s / r) ^ k) * ENNReal.ofReal r ^ n := by
  rw [← ENNReal.ofReal_pow hs, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc s ^ n = (s / r) ^ n * r ^ n := by rw [div_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ h hr.le) hk) (by positivity)
theorem nm_low {k : ℕ} {F : DS} {s r : ℝ} (o : Ord k F) (hs : 0 ≤ s) (h : s ≤ r) (hr : 0 < r) :
    nm s F ≤ ENNReal.ofReal ((s / r) ^ k) * nm r F := by
  unfold nm; rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  by_cases hp : p.1 + p.2 < k
  · rw [o p hp]; simp
  · rw [mul_left_comm]; exact mul_le_mul' le_rfl (scale hs h hr (by omega))

/-- Σ |F_jk| (j+k+1)⁵ r^(j+k) -/
noncomputable def wn (r : ℝ) (F : DS) : ℝ≥0∞ :=
  ∑' p : ℕ × ℕ, ‖cf F p‖ₑ * ((p.1 + p.2 + 1 : ℕ) : ℝ≥0∞) ^ 5 * ENNReal.ofReal r ^ (p.1 + p.2)

theorem nm_le_wn (r : ℝ) (F : DS) : nm r F ≤ wn r F := ENNReal.tsum_le_tsum fun p => by
  refine mul_le_mul' (le_mul_of_one_le_right' (one_le_pow₀ ?_)) le_rfl
  exact_mod_cast Nat.succ_pos _
theorem wn_le (r : ℝ) {F G : DS} (h : ∀ p, ‖cf F p‖ ≤ ‖cf G p‖) : wn r F ≤ wn r G := ENNReal.tsum_le_tsum fun p => by
  gcongr; rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h p)
theorem wn_mono {s r : ℝ} (h : s ≤ r) (F : DS) : wn s F ≤ wn r F := ENNReal.tsum_le_tsum fun p => by
  gcongr
theorem wn_add (r : ℝ) (F G : DS) : wn r (F + G) ≤ wn r F + wn r G := by
  unfold wn; rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [cf_add, ← add_mul, ← add_mul]; gcongr; exact enorm_add_le _ _
theorem wn_mul (r : ℝ) (F G : DS) : wn r (F * G) ≤ wn r F * wn r G := by
  set R := ENNReal.ofReal r
  let A : DS → ℕ → ℕ → ℝ≥0∞ := fun F j k => ‖cf F (j, k)‖ₑ * ((j + k + 1 : ℕ) : ℝ≥0∞) ^ 5 * R ^ (j + k)
  have it : ∀ F, wn r F = ∑' j, ∑' k, A F j k := fun F => ENNReal.tsum_prod (f := A F)
  have pt : ∀ j k, A (F * G) j k ≤
      ∑ a ∈ antidiagonal j, ∑ b ∈ antidiagonal k, A F a.1 b.1 * A G a.2 b.2 := fun j k => by
    simp only [A]; rw [cf_mul, mul_assoc]
    refine (mul_le_mul' ((enorm_sum_le _ _).trans (sum_le_sum fun a _ => enorm_sum_le _ _)) le_rfl).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun a ha => ?_
    rw [sum_mul]
    refine sum_le_sum fun b hb => ?_
    simp only [HasAntidiagonal.mem_antidiagonal] at ha hb
    have w : ((j + k + 1 : ℕ) : ℝ≥0∞) ≤ ((a.1 + b.1 + 1 : ℕ) : ℝ≥0∞) * ((a.2 + b.2 + 1 : ℕ) : ℝ≥0∞) := by
      rw [← ha, ← hb]; exact_mod_cast (by nlinarith [Nat.zero_le ((a.1 + b.1) * (a.2 + b.2))] :
        a.1 + a.2 + (b.1 + b.2) + 1 ≤ (a.1 + b.1 + 1) * (a.2 + b.2 + 1))
    rw [enorm_mul]
    refine (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' w 5) le_rfl)).trans (le_of_eq ?_)
    rw [← ha, ← hb, show a.1 + a.2 + (b.1 + b.2) = (a.1 + b.1) + (a.2 + b.2) by ring, pow_add]; ring
  rw [it, it, it]
  calc _ ≤ ∑' j, ∑' k, ∑ a ∈ antidiagonal j, ∑ b ∈ antidiagonal k, A F a.1 b.1 * A G a.2 b.2 :=
        ENNReal.tsum_le_tsum fun j => ENNReal.tsum_le_tsum fun k => pt j k
    _ = ∑' j, ∑ a ∈ antidiagonal j, (∑' k, A F a.1 k) * ∑' k, A G a.2 k := by
        refine tsum_congr fun j => ?_
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        exact sum_congr rfl fun a _ => cauchy (A F a.1) (A G a.2)
    _ = _ := cauchy (fun j => ∑' k, A F j k) (fun j => ∑' k, A G j k)
theorem wn_K_mul (r : ℝ) (c : ℂ) (F : DS) : wn r (K c * F) = ‖c‖ₑ * wn r F := by
  unfold wn; rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [cf_K_mul, enorm_mul]; ring
/-- In one variable. -/
theorem wn_emb (r : ℝ) (g : PowerSeries ℂ) :
    wn r (emb g) = ∑' i, ‖coeff i g‖ₑ * ((i + 1 : ℕ) : ℝ≥0∞) ^ 5 * ENNReal.ofReal r ^ i := by
  refine (ENNReal.tsum_prod (f := fun j k => ‖cf (emb g) (j, k)‖ₑ * ((j + k + 1 : ℕ) : ℝ≥0∞) ^ 5 *
    ENNReal.ofReal r ^ (j + k))).trans (tsum_congr fun j => ?_)
  rw [tsum_eq_single 0 (fun k hk => by rw [cf_emb, if_neg hk]; simp)]
  rw [cf_emb, if_pos rfl]; simp
/-- The weight costs a part of the radius. -/
theorem wn_loss {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (F : DS) :
    wn (r * Real.exp (-δ)) F ≤ ENNReal.ofReal (9375 / δ ^ 5) * nm r F := by
  unfold wn nm; rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [mul_assoc, mul_left_comm (ENNReal.ofReal _)]
  refine mul_le_mul' le_rfl ?_
  set n := p.1 + p.2
  have h1 : ((n + 1 : ℕ) : ℝ) ^ 5 * Real.exp (-δ) ^ n ≤ 9375 / δ ^ 5 := by
    have a := rpow_exp ((n + 1 : ℕ) : ℝ) δ 5 (by positivity) hδ (by norm_num)
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast] at a
    have e : Real.exp (-δ) ^ n = Real.exp δ * Real.exp (-(δ * ((n + 1 : ℕ) : ℝ))) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have e3 : Real.exp δ ≤ 3 := (Real.exp_le_exp.mpr hδ1).trans (by linarith [Real.exp_one_lt_d9])
    calc _ = Real.exp δ * (((n + 1 : ℕ) : ℝ) ^ 5 * Real.exp (-(δ * ((n + 1 : ℕ) : ℝ)))) := by rw [e]; ring
      _ ≤ 3 * (((5 : ℕ) : ℝ) / δ) ^ 5 := by gcongr
      _ = _ := by rw [div_pow]; norm_num; ring
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ = ((n + 1 : ℕ) : ℝ) ^ 5 * Real.exp (-δ) ^ n * r ^ n := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr
/-- If F = O_k, then r^{-k}‖F‖ is nondecreasing in r. -/
theorem wn_low {k : ℕ} {F : DS} {s r : ℝ} (o : Ord k F) (hs : 0 ≤ s) (h : s ≤ r) (hr : 0 < r) :
    wn s F ≤ ENNReal.ofReal ((s / r) ^ k) * wn r F := by
  unfold wn; rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  by_cases hp : p.1 + p.2 < k
  · rw [o p hp]; simp
  · rw [mul_left_comm]; exact mul_le_mul' le_rfl (scale hs h hr (by omega))
/-- The derivative is controlled by the weight, on the same radius. -/
theorem dz_wn {r : ℝ} (hr : 0 < r) (F : DS) : nm r (dz F) ≤ ENNReal.ofReal r⁻¹ * wn r F := by
  have inj : Function.Injective fun p : ℕ × ℕ => (p.1 + 1, p.2) := fun p q h => by
    simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2
  unfold wn; rw [← ENNReal.tsum_mul_left]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective inj _)
  refine ENNReal.tsum_le_tsum fun p => ?_
  have hc : ‖(p.1 : ℂ) + 1‖ₑ ≤ ((p.1 + 1 + p.2 + 1 : ℕ) : ℝ≥0∞) ^ 5 := by
    rw [← Nat.cast_succ, ← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
    exact_mod_cast (show p.1 + 1 ≤ p.1 + 1 + p.2 + 1 by omega).trans (Nat.le_self_pow (by norm_num) _)
  have hr1 : ENNReal.ofReal r⁻¹ * ENNReal.ofReal r = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]
  rw [dz, cf_ofCf, enorm_mul]
  calc _ ≤ ((p.1 + 1 + p.2 + 1 : ℕ) : ℝ≥0∞) ^ 5 * ‖cf F (p.1 + 1, p.2)‖ₑ * ENNReal.ofReal r ^ (p.1 + p.2) := by gcongr
    _ = (ENNReal.ofReal r⁻¹ * ENNReal.ofReal r) * (((p.1 + 1 + p.2 + 1 : ℕ) : ℝ≥0∞) ^ 5 *
        ‖cf F (p.1 + 1, p.2)‖ₑ * ENNReal.ofReal r ^ (p.1 + p.2)) := by rw [hr1, one_mul]
    _ = _ := by rw [show p.1 + 1 + p.2 = p.1 + p.2 + 1 by ring, pow_succ]; ring

end Treschev
