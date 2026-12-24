import Treschev.Step
import Treschev.Newton
set_option linter.deprecated false

/-! Infinitely many Newton steps. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-- **The iteration never stops.** Y = C r₀⁻¹ ε₀. All pairs satisfy S(·, r₀ + 2Y) on radii at least r₀/2. -/
theorem all_steps (θ γ τ : ℝ) (hθ : Real.cos (θ / 2) ≠ 0) (hγ : 0 < γ) (hτ : 0 < τ) (hd : Dio (mu θ * mu θ) γ τ) :
    ∃ C b : ℝ, 1 ≤ C ∧ 0 < b ∧ ∀ (q : PowerSeries ℂ) (φ : DS) (r0 e0 Y : ℝ), St θ q φ r0 r0 → r0 ≤ 1 → 0 ≤ e0 →
      Ord 3 (EE (ka θ) (mu θ) q φ) → nm r0 (EE (ka θ) (mu θ) q φ) ≤ ENNReal.ofReal e0 → Y = C * r0⁻¹ * e0 → Y ≤ 1 / 2 →
      r0 + 2 * Y ≤ b →
      ∃ (Q : ℕ → PowerSeries ℂ) (Φ : ℕ → DS) (R : ℕ → ℝ), Q 0 = q ∧ Φ 0 = φ ∧ ∀ n,
        St θ (Q n) (Φ n) (R n) (r0 + 2 * Y) ∧ r0 / 2 ≤ R n ∧ R n ≤ r0 ∧
        nm (R n) (EE (ka θ) (mu θ) (Q n) (Φ n)) ≤ ENNReal.ofReal (Y ^ 2 ^ n) ∧
        nm (r0 / 2) (Φ (n + 1) - Φ n) ≤ ENNReal.ofReal (Y ^ 2 ^ n) ∧
        n1 (r0 / 2) (Q (n + 1) - Q n) ≤ ENNReal.ofReal (8 * Y ^ 2 ^ n) := by
  obtain ⟨C, b, C1, hb, -, S⟩ := newton_step θ γ τ hθ hγ hτ hd
  set T0 := ((1 : ℝ) / 9) ^ (-τ) with hT0
  have T01 : 1 ≤ T0 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) (by linarith)
  set g := (2 : ℝ) ^ τ with hg
  have g1 : 1 ≤ g := Real.one_le_rpow (by norm_num) hτ.le
  set a := 2 ^ 7 * g ^ 2 with ha
  have a1 : 1 ≤ a := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ g1)
  set M := C * 2 * 9 ^ 7 * T0 ^ 2 with hM
  have M1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ T01)
  refine ⟨M * a, b, one_le_mul_of_one_le_of_one_le M1 a1, hb, ?_⟩
  intro q φ r0 e0 Y s0 hr1 he0 oE nE hY Y2 hYb
  have r00 := s0.rpos
  have x1 : 1 ≤ r0⁻¹ := one_le_inv_iff₀.mpr ⟨r00, hr1⟩
  set Ke := M * r0⁻¹ with hKe
  have Ke1 : 1 ≤ Ke := one_le_mul_of_one_le_of_one_le M1 x1
  have Y' : Ke * a * e0 = Y := by rw [hY, hKe]; ring
  have Y0 : 0 ≤ Y := by rw [← Y']; positivity
  -- the bounds of the errors
  let ε : ℕ → ℝ := fun n => Nat.rec e0 (fun n x => Ke * a ^ n * x ^ 2) n
  have ε0 : ∀ n, 0 ≤ ε n := fun n => by
    induction n with
    | zero => exact he0
    | succ n ih => show 0 ≤ Ke * a ^ n * ε n ^ 2; positivity
  have it : ∀ n, Ke * a ^ (n + 1) * ε n ≤ Y ^ 2 ^ n := fun n => by
    have := newton_iteration ε Ke a (by linarith) a1 ε0 (fun n => le_rfl) n
    rwa [show Ke * a * ε 0 = Y from Y'] at this
  have stepb : ∀ n, Ke * a ^ n * ε n ≤ Y ^ 2 ^ n := fun n => by
    refine le_trans ?_ (it n)
    have := pow_le_pow_right₀ a1 (Nat.le_succ n)
    have := ε0 n
    gcongr
  have εb : ∀ n, ε n ≤ Y ^ 2 ^ n := fun n =>
    (le_mul_of_one_le_left (ε0 n) (one_le_mul_of_one_le_of_one_le Ke1 (one_le_pow₀ a1))).trans (stepb n)
  -- closeness and radii
  let β : ℕ → ℝ := fun n => r0 + ∑ i ∈ range n, Y ^ 2 ^ i
  have βb : ∀ n, β n ≤ r0 + 2 * Y := fun n => add_le_add le_rfl (sum_double_exp Y Y0 Y2 n)
  let δ : ℕ → ℝ := fun n => 1 / 9 * (1 / 2) ^ n
  let R : ℕ → ℝ := fun n => r0 * Real.exp (-(2 / 3 * (1 - (1 / 2) ^ n)))
  have Rs : ∀ n, R (n + 1) = R n * Real.exp (-(3 * δ n)) := fun n => by
    show r0 * _ = r0 * _ * _
    rw [mul_assoc, ← Real.exp_add]; congr 2
    show -(2 / 3 * (1 - (1 / 2 : ℝ) ^ (n + 1))) = -(2 / 3 * (1 - (1 / 2) ^ n)) + -(3 * (1 / 9 * (1 / 2) ^ n))
    rw [pow_succ]; ring
  have h2n : ∀ n : ℕ, 0 < (1 / 2 : ℝ) ^ n ∧ (1 / 2 : ℝ) ^ n ≤ 1 := fun n => ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have R2 : ∀ n, r0 / 2 ≤ R n := fun n => by
    have : (1 / 2 : ℝ) ≤ Real.exp (-(2 / 3 * (1 - (1 / 2) ^ n))) := by
      calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
        _ ≤ _ := Real.exp_le_exp.mpr (by have := Real.log_two_gt_d9; have := (h2n n).1; linarith)
    show r0 / 2 ≤ r0 * _
    nlinarith
  have R1 : ∀ n, R n ≤ r0 := fun n => mul_le_of_le_one_right r00.le (Real.exp_le_one_iff.mpr (by have := (h2n n).2; linarith))
  have R0 : ∀ n, 0 < R n := fun n => by have := R2 n; linarith
  -- constants of the n-th step
  have cst : ∀ n, C * ((R n)⁻¹ * (δ n)⁻¹ ^ 7 * ((δ n) ^ (-τ)) ^ 2) ≤ Ke * a ^ n := fun n => by
    have i1 : (R n)⁻¹ ≤ 2 * r0⁻¹ := by
      calc (R n)⁻¹ ≤ (r0 / 2)⁻¹ := inv_anti₀ (by positivity) (R2 n)
        _ = _ := by field_simp
    have i2 : (δ n)⁻¹ = 9 * 2 ^ n := by show (1 / 9 * (1 / 2 : ℝ) ^ n)⁻¹ = _; rw [mul_inv, ← inv_pow]; norm_num
    have i3 : (δ n) ^ (-τ) = T0 * g ^ n := by
      show (1 / 9 * (1 / 2 : ℝ) ^ n) ^ (-τ) = _
      rw [Real.mul_rpow (by norm_num) (by positivity), ← hT0]; congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hg, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 1; ring
    rw [i2, i3]
    calc _ ≤ C * ((2 * r0⁻¹) * (9 * 2 ^ n) ^ 7 * (T0 * g ^ n) ^ 2) := by gcongr
      _ = _ := by rw [hKe, hM, ha, mul_pow (2 ^ 7 : ℝ), ← pow_mul (2 : ℝ), ← pow_mul g]; ring
  have le : ∀ {x y : ℝ}, x ≤ y → ENNReal.ofReal x ≤ ENNReal.ofReal y := ENNReal.ofReal_le_ofReal
  -- the sequence
  let P : ℕ → PowerSeries ℂ × DS → Prop := fun n p => St θ p.1 p.2 (R n) (β n) ∧
    Ord 3 (EE (ka θ) (mu θ) p.1 p.2) ∧ nm (R n) (EE (ka θ) (mu θ) p.1 p.2) ≤ ENNReal.ofReal (ε n)
  have step : ∀ n p, P n p → ∃ p', P (n + 1) p' ∧ nm (r0 / 2) (p'.2 - p.2) ≤ ENNReal.ofReal (Y ^ 2 ^ n) ∧
      n1 (r0 / 2) (p'.1 - p.1) ≤ ENNReal.ofReal (8 * Y ^ 2 ^ n) := fun n p hp => by
    have δ0 : 0 < δ n := by show 0 < 1 / 9 * (1 / 2 : ℝ) ^ n; positivity
    have δ1 : δ n ≤ 1 := by show 1 / 9 * (1 / 2 : ℝ) ^ n ≤ 1; have := (h2n n).2; linarith
    have cn := (mul_le_mul_of_nonneg_right (cst n) (ε0 n)).trans (stepb n)
    obtain ⟨dq, u, a1', a2, a3, a4, a5⟩ := S p.1 p.2 (R n) (β n) (δ n) (ε n) _ hp.1 ((βb n).trans hYb) hp.2.1 hp.2.2 (ε0 n) δ0 δ1
      rfl (cn.trans (pow_le_one₀ Y0 (by linarith)))
    rw [← Rs] at a1' a3 a5
    refine ⟨(p.1 + dq, p.2 + u), ⟨a1'.mono (R0 _) le_rfl ?_, a4, a5.trans (le ?_)⟩, ?_, ?_⟩
    · show β n + _ ≤ r0 + ∑ i ∈ range (n + 1), Y ^ 2 ^ i
      rw [sum_range_succ, ← add_assoc]; exact add_le_add le_rfl cn
    · exact mul_le_mul_of_nonneg_right (cst n) (sq_nonneg _)
    · rw [show (p.1 + dq, p.2 + u).2 - p.2 = u from add_sub_cancel_left _ _]
      exact (nm_mono _ (R2 (n + 1)) _).trans (a3.trans (le cn))
    · rw [show (p.1 + dq, p.2 + u).1 - p.1 = dq from add_sub_cancel_left _ _]
      refine (n1_mono (R2 n) _).trans (a2.trans (le ?_))
      have h := mul_le_mul ((R1 n).trans hr1) (εb n) (ε0 n) zero_le_one
      linarith
  have ini : P 0 (q, φ) := by
    have r : R 0 = r0 := by show r0 * _ = r0; simp
    have t : β 0 = r0 := by show r0 + _ = r0; simp
    refine ⟨?_, oE, ?_⟩
    · rw [r, t]; exact s0
    · rw [r]; exact nE
  let F : ∀ n, {p // P n p} := fun n => Nat.rec ⟨(q, φ), ini⟩ (fun n s => ⟨(step n s.1 s.2).choose, (step n s.1 s.2).choose_spec.1⟩) n
  have FS : ∀ n, nm (r0 / 2) ((F (n + 1)).1.2 - (F n).1.2) ≤ ENNReal.ofReal (Y ^ 2 ^ n) ∧
      n1 (r0 / 2) ((F (n + 1)).1.1 - (F n).1.1) ≤ ENNReal.ofReal (8 * Y ^ 2 ^ n) :=
    fun n => (step n (F n).1 (F n).2).choose_spec.2
  exact ⟨fun n => (F n).1.1, fun n => (F n).1.2, R, rfl, rfl, fun n => ⟨(F n).2.1.mono (R0 n) le_rfl (βb n), R2 n, R1 n,
    (F n).2.2.2.trans (le (εb n)), (FS n).1, (FS n).2⟩⟩

end Treschev
