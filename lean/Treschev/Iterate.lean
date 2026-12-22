import Treschev.NextStep
import Treschev.Persistence
set_option linter.deprecated false

/-! # One full step (correction + survival of the hypotheses), and the infinite iteration. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

variable {θ K1 : ℝ} {N0 : ℕ} {h0 w0 : ℂ}

theorem St.mono_t {q φ ρ t t'} (s : St θ N0 K1 h0 w0 q φ ρ t) (h : t ≤ t') : St θ N0 K1 h0 w0 q φ ρ t' := by
  have le : ENNReal.ofReal t ≤ ENNReal.ofReal t' := ENNReal.ofReal_le_ofReal h
  exact ⟨s.sym, s.odd, s.one, s.qe, s.pos, s.t0.trans h, s.z.trans le, s.c.trans le, s.dv.trans le, s.f.trans le, s.fz.trans le,
    s.qK.trans (ENNReal.ofReal_le_ofReal (by linarith)), s.h.trans le, s.w.trans le, s.ord⟩

/-- **One full step.** C depends only on θ, γ, τ, K1, h0, w0. -/
theorem next_step (θ γ τ K1 : ℝ) (h0 w0 : ℂ) (N0 : ℕ) (hθ : Real.cos (θ / 2) ≠ 0) (hγ : 0 < γ) (hτ : 0 < τ) (hK : 0 ≤ K1)
    (h00 : h0 ≠ 0) (w00 : w0 ≠ 0) (hN : 2 ≤ N0) (hd : Dio (mu θ * mu θ) γ τ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : PowerSeries ℂ) (φ : DS) (ρ t δ e : ℝ), St θ N0 K1 h0 w0 q φ ρ t →
      400 * t ≤ 1 → 4 * t ≤ ‖h0‖ → 4 * t ≤ ‖w0‖ → 0 < δ → 8 * δ ≤ 1 → ρ ≤ 1 → 0 ≤ e →
      nm ρ (EE (ka θ) (mu θ) q φ) ≤ ENNReal.ofReal e →
      C * (ρ⁻¹ ^ 3 * δ⁻¹ ^ 13 * (δ ^ (-τ)) ^ 4) * e ≤ 1 →
      ∃ (dq : PowerSeries ℂ) (u : DS),
        St θ N0 K1 h0 w0 (q + dq) (φ + u) (ρ * Real.exp (-(8 * δ))) (t + C * (ρ⁻¹ ^ 3 * δ⁻¹ ^ 13 * (δ ^ (-τ)) ^ 4) * e) ∧
        nm (ρ * Real.exp (-(8 * δ))) (EE (ka θ) (mu θ) (q + dq) (φ + u)) ≤
          ENNReal.ofReal (C * (ρ⁻¹ ^ 3 * δ⁻¹ ^ 13 * (δ ^ (-τ)) ^ 4) * e ^ 2) ∧
        nm (ρ * Real.exp (-(8 * δ))) u ≤ ENNReal.ofReal (C * (ρ⁻¹ ^ 3 * δ⁻¹ ^ 13 * (δ ^ (-τ)) ^ 4) * e) ∧
        n1 ρ (PowerSeries.subst (vS φ θ) dq) ≤ ENNReal.ofReal (9 * ρ * e) ∧
        ∀ i < N0 + 1, coeff i dq = 0 := by
  obtain ⟨Cp, Cp1, P⟩ := prop_two (ka θ) γ τ (K1 + 1) h0 w0 hγ hτ (by linarith) h00 w00
  obtain ⟨D, D1, Q⟩ := next_core (θ := θ) (K1 := K1) (N0 := N0) (h0 := h0) (w0 := w0) hθ hK h00 w00 hN
  refine ⟨D * (Cp + 1) + Cp, by nlinarith, ?_⟩
  intro q φ ρ t δ e s t1 t2 t3 hδ hδ8 hρ1 he nE hs
  have hδ1 : δ ≤ 1 := by linarith
  have ρ0 := s.pos
  set x := ρ⁻¹
  set y := δ⁻¹
  set T := δ ^ (-τ)
  have x1 : 1 ≤ x := one_le_inv_iff₀.mpr ⟨ρ0, hρ1⟩
  have y1 : 1 ≤ y := one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩
  have T1 : 1 ≤ T := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have x0 : 0 < x := by linarith
  have y0 : 0 < y := by linarith
  have T0 : 0 < T := by linarith
  set Z := x ^ 3 * y ^ 13 * T ^ 4 with hZ
  have Z0 : 0 ≤ Z := by positivity
  have mon : ∀ i j l, i ≤ 3 → j ≤ 13 → l ≤ 4 → x ^ i * y ^ j * T ^ l ≤ Z := fun i j l hi hj hl =>
    mul_le_mul (mul_le_mul (pow_le_pow_right₀ x1 hi) (pow_le_pow_right₀ y1 hj) (by positivity) (by positivity))
      (pow_le_pow_right₀ T1 hl) (by positivity) (by positivity)
  set C := D * (Cp + 1) + Cp with hC
  have CpC : Cp ≤ C := by nlinarith
  have le : ∀ {x y : ℝ}, x ≤ y → ENNReal.ofReal x ≤ ENNReal.ofReal y := ENNReal.ofReal_le_ofReal
  have E1 : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have E0 := Real.exp_pos (-δ)
  have G := s.good hθ hK h00 w00 t1 t2 t3 (r := ρ * Real.exp (-δ) * Real.exp (-δ))
    ((mul_le_of_le_one_right (by positivity) E1).trans (mul_le_of_le_one_right ρ0.le E1))
  have small : Cp * x * y ^ 4 * T ^ 2 * e ≤ 1 := by
    refine le_trans ?_ hs
    have := mon 1 4 2 (by omega) (by omega) (by omega)
    calc _ = Cp * (x ^ 1 * y ^ 4 * T ^ 2) * e := by ring
      _ ≤ _ := by gcongr
  obtain ⟨dq, u, r1, r2, r3, r4, r5, r6, r7⟩ := P (mu θ) (vS φ θ) q (zS φ θ) φ ρ t δ e mu_norm hd hδ hδ1 hρ1 he G nE small
  obtain ⟨uo, dc⟩ := r4 N0 s.ord
  set ω := Cp * y ^ 3 * T ^ 2 * e with hω
  have ω0 : 0 ≤ ω := by positivity
  have big : D * (x ^ 3 * y ^ 10 * (ω + y ^ 3 * e)) ≤ C * Z * e := by
    have a1 := mon 3 13 2 (by omega) (by omega) (by omega)
    have a2 := mon 3 13 0 (by omega) (by omega) (by omega)
    calc _ = D * (Cp * (x ^ 3 * y ^ 13 * T ^ 2) + x ^ 3 * y ^ 13 * T ^ 0) * e := by rw [hω]; ring
      _ ≤ D * (Cp * Z + Z) * e := by gcongr
      _ = D * (Cp + 1) * Z * e := by ring
      _ ≤ _ := by gcongr; rw [hC]; linarith
  have S := Q q dq φ u ρ t δ e ω s t1 t2 t3 hδ hδ8 hρ1 he ω0 r1 r2 r3 uo dc r5 r6 (big.trans hs)
  have r58 : ρ * Real.exp (-(8 * δ)) ≤ ρ * Real.exp (-(5 * δ)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ρ0.le
  refine ⟨dq, u, S.mono_t (by linarith), (nm_mono _ r58 _).trans (r7.trans (le ?_)), (nm_mono _ r58 _).trans (r6.trans (le ?_)), r5, dc⟩
  · have := mon 3 11 4 (by omega) (by omega) (by omega)
    calc _ = Cp * (x ^ 3 * y ^ 11 * T ^ 4) * e ^ 2 := by ring
      _ ≤ _ := by gcongr
  · have := mon 0 3 2 (by omega) (by omega) (by omega)
    calc _ = Cp * (x ^ 0 * y ^ 3 * T ^ 2) * e := by rw [hω]; ring
      _ ≤ _ := by gcongr

/-- **The iteration never stops.** If C ρ₀⁻³ e₀ and the initial defect t₀ are small, there is an infinite sequence of
approximate solutions, all satisfying the hypotheses with the same constants on radii ≥ ρ₀/2, with
superexponentially small errors and corrections. -/
theorem all_steps (θ γ τ K1 : ℝ) (h0 w0 : ℂ) (N0 : ℕ) (hθ : Real.cos (θ / 2) ≠ 0) (hγ : 0 < γ) (hτ : 0 < τ) (hK : 0 ≤ K1)
    (h00 : h0 ≠ 0) (w00 : w0 ≠ 0) (hN : 2 ≤ N0) (hd : Dio (mu θ * mu θ) γ τ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q0 : PowerSeries ℂ) (φ0 : DS) (ρ0 t0 e0 : ℝ), St θ N0 K1 h0 w0 q0 φ0 ρ0 t0 → ρ0 ≤ 1 → 0 ≤ e0 →
      nm ρ0 (EE (ka θ) (mu θ) q0 φ0) ≤ ENNReal.ofReal e0 →
      C * ρ0⁻¹ ^ 3 * e0 ≤ 1 / 2 → 400 * (t0 + 2 * (C * ρ0⁻¹ ^ 3 * e0)) ≤ 1 →
      4 * (t0 + 2 * (C * ρ0⁻¹ ^ 3 * e0)) ≤ ‖h0‖ → 4 * (t0 + 2 * (C * ρ0⁻¹ ^ 3 * e0)) ≤ ‖w0‖ →
      ∃ (Q : ℕ → PowerSeries ℂ) (Φ : ℕ → DS) (R : ℕ → ℝ), Q 0 = q0 ∧ Φ 0 = φ0 ∧ ∀ n,
        St θ N0 K1 h0 w0 (Q n) (Φ n) (R n) (t0 + 2 * (C * ρ0⁻¹ ^ 3 * e0)) ∧ ρ0 / 2 ≤ R n ∧ R n ≤ ρ0 ∧
        nm (R n) (EE (ka θ) (mu θ) (Q n) (Φ n)) ≤ ENNReal.ofReal ((C * ρ0⁻¹ ^ 3 * e0) ^ 2 ^ n) ∧
        nm (ρ0 / 2) (Φ (n + 1) - Φ n) ≤ ENNReal.ofReal ((C * ρ0⁻¹ ^ 3 * e0) ^ 2 ^ n) ∧
        n1 (R n) (PowerSeries.subst (vS (Φ n) θ) (Q (n + 1) - Q n)) ≤ ENNReal.ofReal (9 * (C * ρ0⁻¹ ^ 3 * e0) ^ 2 ^ n) ∧
        ∀ i < N0 + 1, coeff i (Q (n + 1) - Q n) = 0 := by
  obtain ⟨C, C1, S⟩ := next_step θ γ τ K1 h0 w0 N0 hθ hγ hτ hK h00 w00 hN hd
  set T0 := ((1 : ℝ) / 24) ^ (-τ) with hT0
  have T01 : 1 ≤ T0 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) (by linarith)
  set b := (2 : ℝ) ^ τ with hb
  have b1 : 1 ≤ b := Real.one_le_rpow (by norm_num) hτ.le
  set a := 2 ^ 13 * b ^ 4 with ha
  have a1 : 1 ≤ a := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ b1)
  set M := C * 8 * 24 ^ 13 * T0 ^ 4 with hM
  have M1 : 1 ≤ M := by
    have : 1 ≤ T0 ^ 4 := one_le_pow₀ T01
    rw [hM]; nlinarith
  refine ⟨M * a, one_le_mul_of_one_le_of_one_le M1 a1, ?_⟩
  intro q0 φ0 ρ0 t0 e0 s0 hρ1 he0 nE hY t1 t2 t3
  have ρ00 := s0.pos
  have x1 : 1 ≤ ρ0⁻¹ := one_le_inv_iff₀.mpr ⟨ρ00, hρ1⟩
  set Ke := M * ρ0⁻¹ ^ 3 with hKe
  have Ke1 : 1 ≤ Ke := one_le_mul_of_one_le_of_one_le M1 (one_le_pow₀ x1)
  have Y' : M * a * ρ0⁻¹ ^ 3 * e0 = Ke * a * e0 := by rw [hKe]; ring
  rw [Y'] at hY t1 t2 t3 ⊢
  set Y := Ke * a * e0 with hYd
  have Y0 : 0 ≤ Y := by positivity
  let ε : ℕ → ℝ := fun n => Nat.rec e0 (fun n x => Ke * a ^ n * x ^ 2) n
  have ε0 : ∀ n, 0 ≤ ε n := fun n => by
    induction n with
    | zero => exact he0
    | succ n ih => show 0 ≤ Ke * a ^ n * ε n ^ 2; positivity
  let tn : ℕ → ℝ := fun n => Nat.rec t0 (fun n x => x + Ke * a ^ n * ε n) n
  have ts : ∀ n, tn (n + 1) = tn n + Ke * a ^ n * ε n := fun n => rfl
  have it := newton_iteration ε Ke a (by linarith) a1 ε0 (fun n => le_rfl)
  have tb : ∀ n, tn n ≤ t0 + 2 * Y := fun n => by
    have := persistence ε tn Ke Ke a a (by linarith) (by linarith) a1 (by linarith) le_rfl ε0 (fun n => le_rfl) hY (fun n => (ts n).le) n
    rwa [div_self (by linarith), mul_one] at this
  have stepb : ∀ n, Ke * a ^ n * ε n ≤ Y ^ 2 ^ n := fun n => by
    refine le_trans ?_ (it n)
    have := pow_le_pow_right₀ a1 (Nat.le_succ n)
    have := ε0 n
    gcongr
  have εb : ∀ n, ε n ≤ Y ^ 2 ^ n := fun n => by
    refine le_trans ?_ (stepb n)
    exact le_mul_of_one_le_left (ε0 n) (one_le_mul_of_one_le_of_one_le Ke1 (one_le_pow₀ a1))
  let δ : ℕ → ℝ := fun n => 1 / 24 * (1 / 2) ^ n
  let R : ℕ → ℝ := fun n => ρ0 * Real.exp (-(2 / 3 * (1 - (1 / 2) ^ n)))
  have Rs : ∀ n, R (n + 1) = R n * Real.exp (-(8 * δ n)) := fun n => by
    show ρ0 * _ = ρ0 * _ * _
    rw [mul_assoc, ← Real.exp_add]; congr 2
    show -(2 / 3 * (1 - (1 / 2 : ℝ) ^ (n + 1))) = -(2 / 3 * (1 - (1 / 2) ^ n)) + -(8 * (1 / 24 * (1 / 2) ^ n))
    rw [pow_succ]; ring
  have h2n : ∀ n : ℕ, 0 < (1 / 2 : ℝ) ^ n ∧ (1 / 2 : ℝ) ^ n ≤ 1 := fun n => ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have R2 : ∀ n, ρ0 / 2 ≤ R n := fun n => by
    have : (1 / 2 : ℝ) ≤ Real.exp (-(2 / 3 * (1 - (1 / 2) ^ n))) := by
      calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
        _ ≤ _ := Real.exp_le_exp.mpr (by have := Real.log_two_gt_d9; have := (h2n n).1; linarith)
    show ρ0 / 2 ≤ ρ0 * _
    nlinarith
  have R1 : ∀ n, R n ≤ ρ0 := fun n => mul_le_of_le_one_right ρ00.le (Real.exp_le_one_iff.mpr (by have := (h2n n).2; linarith))
  have R0 : ∀ n, 0 < R n := fun n => by have := R2 n; linarith
  -- constants of the n-th step
  have cst : ∀ n, C * ((R n)⁻¹ ^ 3 * (δ n)⁻¹ ^ 13 * ((δ n) ^ (-τ)) ^ 4) ≤ Ke * a ^ n := fun n => by
    have i1 : (R n)⁻¹ ≤ 2 * ρ0⁻¹ := by
      calc (R n)⁻¹ ≤ (ρ0 / 2)⁻¹ := inv_anti₀ (by positivity) (R2 n)
        _ = _ := by field_simp
    have i2 : (δ n)⁻¹ = 24 * 2 ^ n := by show (1 / 24 * (1 / 2 : ℝ) ^ n)⁻¹ = _; rw [mul_inv, ← inv_pow]; norm_num
    have i3 : (δ n) ^ (-τ) = T0 * b ^ n := by
      show (1 / 24 * (1 / 2 : ℝ) ^ n) ^ (-τ) = _
      rw [Real.mul_rpow (by norm_num) (by positivity), ← hT0]; congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hb, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 1; ring
    have := (R0 n)
    rw [i2, i3]
    calc _ ≤ C * ((2 * ρ0⁻¹) ^ 3 * (24 * 2 ^ n) ^ 13 * (T0 * b ^ n) ^ 4) := by gcongr
      _ = _ := by rw [hKe, hM, ha, mul_pow (2 ^ 13 : ℝ), ← pow_mul (2 : ℝ), ← pow_mul b]; ring
  let P : ℕ → PowerSeries ℂ × DS → Prop := fun n p => St θ N0 K1 h0 w0 p.1 p.2 (R n) (tn n) ∧
    nm (R n) (EE (ka θ) (mu θ) p.1 p.2) ≤ ENNReal.ofReal (ε n)
  have le : ∀ {x y : ℝ}, x ≤ y → ENNReal.ofReal x ≤ ENNReal.ofReal y := ENNReal.ofReal_le_ofReal
  have step : ∀ n p, P n p → ∃ p', P (n + 1) p' ∧ nm (ρ0 / 2) (p'.2 - p.2) ≤ ENNReal.ofReal (Y ^ 2 ^ n) ∧
      n1 (R n) (PowerSeries.subst (vS p.2 θ) (p'.1 - p.1)) ≤ ENNReal.ofReal (9 * Y ^ 2 ^ n) ∧
      ∀ i < N0 + 1, coeff i (p'.1 - p.1) = 0 := fun n p hp => by
    have tnb := tb n
    have δ0 : 0 < δ n := by show 0 < 1 / 24 * (1 / 2 : ℝ) ^ n; positivity
    have δ8 : 8 * δ n ≤ 1 := by show 8 * (1 / 24 * (1 / 2 : ℝ) ^ n) ≤ 1; have := (h2n n).2; linarith
    have cn := mul_le_mul_of_nonneg_right (cst n) (ε0 n)
    have sm : Ke * a ^ n * ε n ≤ 1 := (stepb n).trans (pow_le_one₀ Y0 (by linarith))
    obtain ⟨dq, u, a1', a2, a3, a4, a5⟩ := S p.1 p.2 (R n) (tn n) (δ n) (ε n) hp.1 (by linarith) (by linarith) (by linarith) δ0 δ8
      ((R1 n).trans hρ1) (ε0 n) hp.2 (cn.trans sm)
    rw [← Rs] at a1' a2 a3
    have e1 : (p.1 + dq, p.2 + u).1 - p.1 = dq := by simp
    have e2 : (p.1 + dq, p.2 + u).2 - p.2 = u := by simp
    refine ⟨(p.1 + dq, p.2 + u), ⟨a1'.mono_t (by rw [ts]; linarith), a2.trans (le ?_)⟩, ?_, ?_, ?_⟩
    · show _ ≤ Ke * a ^ n * ε n ^ 2
      exact mul_le_mul_of_nonneg_right (cst n) (sq_nonneg _)
    · rw [e2]; exact (nm_mono _ (R2 (n + 1)) _).trans (a3.trans (le (cn.trans (stepb n))))
    · rw [e1]; refine a4.trans (le ?_)
      have := εb n
      have := (R1 n).trans hρ1
      have := R0 n
      have h9 : R n * ε n ≤ 1 * Y ^ 2 ^ n := by have := ε0 n; gcongr
      linarith
    · rw [e1]; exact a5
  have ini : P 0 (q0, φ0) := by
    have r : R 0 = ρ0 := by show ρ0 * _ = ρ0; simp
    refine ⟨?_, ?_⟩
    · rw [r]; exact s0
    · rw [r]; exact nE
  let F : ∀ n, {p // P n p} := fun n => Nat.rec ⟨(q0, φ0), ini⟩ (fun n s => ⟨(step n s.1 s.2).choose, (step n s.1 s.2).choose_spec.1⟩) n
  have FS : ∀ n, nm (ρ0 / 2) ((F (n + 1)).1.2 - (F n).1.2) ≤ ENNReal.ofReal (Y ^ 2 ^ n) ∧
      n1 (R n) (PowerSeries.subst (vS (F n).1.2 θ) ((F (n + 1)).1.1 - (F n).1.1)) ≤ ENNReal.ofReal (9 * Y ^ 2 ^ n) ∧
      ∀ i < N0 + 1, coeff i ((F (n + 1)).1.1 - (F n).1.1) = 0 := fun n => (step n (F n).1 (F n).2).choose_spec.2
  exact ⟨fun n => (F n).1.1, fun n => (F n).1.2, R, rfl, rfl, fun n => ⟨(F n).2.1.mono_t (tb n), R2 n, R1 n,
    (F n).2.2.trans (le (εb n)), (FS n).1, (FS n).2.1, (FS n).2.2⟩⟩

end Treschev
