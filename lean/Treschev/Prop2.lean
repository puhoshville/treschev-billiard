import Treschev.Step
set_option linter.deprecated false

/-! # Proposition 2 with one constant, and its structural hypotheses derived from φ. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

theorem Mdiv_eq {γ τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) : Mdiv γ τ δ = 3 / γ * τ ^ τ * δ ^ (-τ) := by
  unfold Mdiv; rw [Real.div_rpow hτ.le hδ.le, Real.rpow_neg hδ.le]; ring

set_option maxHeartbeats 1600000 in
/-- **Proposition 2.** C depends only on κ, γ, τ, K0, h0, w0. If C ρ⁻¹ δ^{-4-2τ} e ≤ 1, one Newton step gives
|Δq∘v|_ρ ≤ 9ρe, |Δφ| ≤ C δ^{-3-2τ} e, |E_new| ≤ C ρ⁻³ δ^{-11-4τ} e² on the radius ρ e^{-5δ};
symmetry, parity and order of vanishing are preserved. -/
theorem prop_two (κ : ℂ) (γ τ K0 : ℝ) (h0 w0 : ℂ) (hγ : 0 < γ) (hτ : 0 < τ) (hK : 0 ≤ K0) (hh0 : h0 ≠ 0) (hw0 : w0 ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (μ : ℂ) (v q : PowerSeries ℂ) (ζ φ : DS) (ρ ε δ e : ℝ), ‖μ‖ = 1 → Dio (μ * μ) γ τ →
      0 < δ → δ ≤ 1 → ρ ≤ 1 → 0 ≤ e →
      Good κ μ v ζ q φ ρ ε K0 h0 w0 (ρ * Real.exp (-δ) * Real.exp (-δ)) →
      nm ρ (EE κ μ q φ) ≤ ENNReal.ofReal e →
      C * ρ⁻¹ * δ⁻¹ ^ 4 * (δ ^ (-τ)) ^ 2 * e ≤ 1 →
      ∃ (dq : PowerSeries ℂ) (u : DS), EvenQ dq ∧ sw u = u ∧ par u = -u ∧
        (∀ n, Ord n (EE κ μ q φ) → Ord n u ∧ ∀ i < n + 1, coeff i dq = 0) ∧
        n1 ρ (dq.subst v) ≤ ENNReal.ofReal (9 * ρ * e) ∧
        nm (ρ * Real.exp (-(5 * δ))) u ≤ ENNReal.ofReal (C * δ⁻¹ ^ 3 * (δ ^ (-τ)) ^ 2 * e) ∧
        nm (ρ * Real.exp (-(5 * δ))) (EE κ μ (q + dq) (φ + u)) ≤
          ENNReal.ofReal (C * ρ⁻¹ ^ 3 * δ⁻¹ ^ 11 * (δ ^ (-τ)) ^ 4 * e ^ 2) := by
  have ha : 0 < ‖h0‖ := norm_pos_iff.mpr hh0
  have hb : 0 < ‖w0‖ := norm_pos_iff.mpr hw0
  set a := ‖h0‖
  set b := ‖w0‖
  set k := ‖κ‖ with hk
  have k0 : 0 ≤ k := norm_nonneg κ
  set M0 := 3 / γ * τ ^ τ with hM0
  have M00 : 0 ≤ M0 := by positivity
  set C1 := 1 + 3 * (1944 * k + 36) with hC1
  set C2 := 3 * (104976 * k ^ 2 + 36) with hC2
  set C3 := 32 * M0 ^ 2 * C1 / a with hC3
  set C4 := 216 * (K0 + 9) * (k + 1) with hC4
  set C5 := 108 * (k + 1) * C3 with hC5
  set C6 := 27 * (16 / a + 2048 / b) * M0 ^ 2 * C1 ^ 2 with hC6
  have c1 : 0 ≤ C1 := by positivity
  have c2 : 0 ≤ C2 := by positivity
  have c3 : 0 ≤ C3 := by positivity
  have c4 : 0 ≤ C4 := by positivity
  have c5 : 0 ≤ C5 := by positivity
  have c6 : 0 ≤ C6 := by positivity
  set C := 1 + 4 * C2 / a + 18 * C2 / b + 216 * (k + 1) * C3 + C3 + (C6 + 24 * C4 * C5 ^ 2) with hC
  have q1 : 0 ≤ 4 * C2 / a := by positivity
  have q2 : 0 ≤ 18 * C2 / b := by positivity
  have q3 : 0 ≤ 216 * (k + 1) * C3 := by positivity
  have q4 : 0 ≤ C6 + 24 * C4 * C5 ^ 2 := by positivity
  refine ⟨C, by linarith, ?_⟩
  intro μ v q ζ φ ρ ε δ e hμ hd hδ hδ1 hρ1 he G nE hs
  have ρ0 := G.ad.rho_pos
  set x := ρ⁻¹ with hx
  set y := δ⁻¹ with hy
  set T := δ ^ (-τ) with hT
  have x1 : 1 ≤ x := one_le_inv_iff₀.mpr ⟨ρ0, hρ1⟩
  have y1 : 1 ≤ y := one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩
  have T1 : 1 ≤ T := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have x0 : 0 < x := by linarith
  have y0 : 0 < y := by linarith
  have T0 : 0 < T := by linarith
  have rx : ρ * x = 1 := mul_inv_cancel₀ ρ0.ne'
  have dy : δ * y = 1 := mul_inv_cancel₀ hδ.ne'
  have eρ : ρ = 1 / x := by rw [hx]; simp
  have eδ : δ = 1 / y := by rw [hy]; simp
  set z := x * y ^ 4 * T ^ 2 * e with hz
  have z0 : 0 ≤ z := by positivity
  have hs' : C * z ≤ 1 := by rw [hz]; calc _ = C * x * y ^ 4 * T ^ 2 * e := by ring
                                       _ ≤ 1 := hs
  have use : ∀ D, 0 ≤ D → D ≤ C → D * z ≤ 1 := fun D _ h => (mul_le_mul_of_nonneg_right h z0).trans hs'
  have ez : e ≤ z := by
    have : 1 ≤ x * y ^ 4 * T ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le x1 (one_le_pow₀ y1)) (one_le_pow₀ T1)
    calc e = 1 * e := (one_mul e).symm
      _ ≤ _ := by rw [hz]; gcongr
  have e1' : e ≤ 1 := ez.trans (by have := use 1 zero_le_one (by linarith); linarith)
  have yz : x * y ^ 4 * e ≤ z := by
    calc x * y ^ 4 * e = x * y ^ 4 * 1 * e := by ring
      _ ≤ _ := by rw [hz]; gcongr; exact one_le_pow₀ T1
  set A1 := 4 / δ ^ 2 * (9 * ρ * e) with hA1
  set R := ρ * δ / 54 with hR
  set A := 4 / δ ^ 2 * (K0 + 9 * ρ * e) with hA
  have R0 : 0 < R := by positivity
  have a1 : A1 ≤ 36 * y ^ 3 * e := by
    have : A1 = 36 * y ^ 2 * (ρ * e) := by rw [hA1, eδ]; field_simp; ring
    rw [this]
    calc _ ≤ 36 * y ^ 3 * (1 * e) := by gcongr <;> norm_num
      _ = _ := by ring
  have a2 : A1 / R = 1944 * y ^ 3 * e := by rw [hA1, hR, eδ]; field_simp; ring
  have a3 : A1 / R ^ 2 = 104976 * (x * y ^ 4 * e) := by rw [hA1, hR, eδ, eρ]; field_simp; ring
  have a4 : A ≤ 4 * (K0 + 9) * y ^ 2 := by
    have : A = 4 * y ^ 2 * (K0 + 9 * (ρ * e)) := by rw [hA, eδ]; field_simp
    rw [this]
    have : ρ * e ≤ 1 := mul_le_one₀ hρ1 he e1'
    calc _ ≤ 4 * y ^ 2 * (K0 + 9 * 1) := by gcongr
      _ = _ := by ring
  set e1 := e + 3 * (k * (A1 / R) + A1) with he1
  have b1 : e1 ≤ C1 * y ^ 3 * e := by
    have : e ≤ y ^ 3 * e := le_mul_of_one_le_left he (one_le_pow₀ y1)
    rw [he1, a2, hC1]; linarith [a1]
  have e10 : 0 ≤ e1 := by rw [he1]; positivity
  set H := 3 * (k ^ 2 * (A1 / R ^ 2) + A1) with hH
  have b2 : H ≤ C2 * z := by
    have : A1 ≤ 36 * z := a1.trans (by
      have : y ^ 3 * e ≤ x * y ^ 4 * e := by
        gcongr
        calc y ^ 3 = 1 * y ^ 3 := by ring
          _ ≤ x * y ^ 4 := by gcongr <;> norm_num
      linarith)
    have h2 : k ^ 2 * (A1 / R ^ 2) ≤ k ^ 2 * (104976 * z) := by rw [a3]; gcongr
    rw [hH, hC2]; linarith
  set M := Mdiv γ τ δ with hM
  have mM : M = M0 * T := Mdiv_eq hτ hδ
  set U := 32 * M ^ 2 * e1 / a with hU
  have b3 : U ≤ C3 * y ^ 3 * T ^ 2 * e := by
    rw [hU, mM, hC3]
    calc _ ≤ 32 * (M0 * T) ^ 2 * (C1 * y ^ 3 * e) / a := by gcongr
      _ = _ := by ring
  have U0 : 0 ≤ U := by rw [hU]; positivity
  set E := Real.exp (-δ) with hE
  have E0 := Real.exp_pos (-δ)
  have E3 : 1 / 3 ≤ E := by
    calc (1 / 3 : ℝ) ≤ Real.exp (-1) := by
          rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  set e2 := 3 / (ρ * E * E * δ) * e1 with he2
  have b4 : e2 ≤ 27 * x * y * (C1 * y ^ 3 * e) := by
    have : 3 / (ρ * E * E * δ) ≤ 27 * x * y := by
      rw [div_le_iff₀ (by positivity)]
      calc (3 : ℝ) = 27 * (1 / 3) * (1 / 3) := by norm_num
        _ ≤ 27 * E * E := by gcongr
        _ = 27 * (ρ * x) * (δ * y) * E * E := by rw [rx, dy]; ring
        _ = _ := by ring
    rw [he2]; gcongr
  have e20 : 0 ≤ e2 := by rw [he2]; positivity
  have hs1 : H ≤ a / 4 := by
    have := use (4 * C2 / a) q1 (by linarith)
    have : 4 * (C2 * z) ≤ a := by
      rw [show 4 * C2 / a * z = 4 * (C2 * z) / a by ring, div_le_one ha] at this; exact this
    linarith
  have hs2 : 9 / 2 * H ≤ b / 4 := by
    have := use (18 * C2 / b) q2 (by linarith)
    have : 18 * (C2 * z) ≤ b := by
      rw [show 18 * C2 / b * z = 18 * (C2 * z) / b by ring, div_le_one hb] at this; exact this
    linarith
  have iR : 1 / R = 54 * x * y := by rw [hR, eδ, eρ]; field_simp
  have hs3 : (k + 1) * U ≤ R / 4 := by
    have := use (216 * (k + 1) * C3) q3 (by linarith)
    have h2 : (k + 1) * U ≤ (k + 1) * (C3 * y ^ 3 * T ^ 2 * e) := by gcongr
    have h3 : (k + 1) * (C3 * y ^ 3 * T ^ 2 * e) * (4 * (1 / R)) ≤ 1 := by
      rw [iR]; calc _ = 216 * (k + 1) * C3 * z := by rw [hz]; ring
        _ ≤ 1 := this
    rw [show 4 * (1 / R) = (R / 4)⁻¹ by field_simp, ← div_eq_mul_inv, div_le_one (by positivity)] at h3
    exact h2.trans h3
  obtain ⟨dq, u, r1, r2, r3, r4, r5, r6, r7⟩ := step_explicit hμ hγ hτ hδ hδ1 hρ1 hd G he nE hA1 hR hA he1 he2 hU hs1 hs2 hs3
  have rad : ρ * E * E * E * E * E = ρ * Real.exp (-(5 * δ)) := by
    rw [show -(5 * δ) = (5 : ℕ) * (-δ) by push_cast; ring, Real.exp_nat_mul]; ring
  rw [rad] at r6 r7
  refine ⟨dq, u, r1, r2, r3, r4, r5, r6.trans (ENNReal.ofReal_le_ofReal (b3.trans ?_)), r7.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have : C3 ≤ C := by linarith
    gcongr
  · have A0 : 0 ≤ A := by rw [hA]; positivity
    have t1 : (16 / a + 2048 / b) * M ^ 2 * e1 * e2 ≤ C6 * (x ^ 3 * y ^ 11 * T ^ 4 * e ^ 2) := by
      calc _ ≤ (16 / a + 2048 / b) * M ^ 2 * (C1 * y ^ 3 * e) * (27 * x * y * (C1 * y ^ 3 * e)) := by gcongr
        _ = C6 * (x ^ 1 * y ^ 7 * T ^ 2 * e ^ 2) := by rw [mM, hC6]; ring
        _ ≤ _ := by gcongr <;> first | assumption | norm_num
    have g1 : k * (A / R) + A ≤ C4 * (x * y ^ 3) := by
      have : A / R ≤ 216 * (K0 + 9) * (x * y ^ 3) := by
        rw [div_eq_mul_one_div, iR]
        calc _ ≤ 4 * (K0 + 9) * y ^ 2 * (54 * x * y) := by gcongr
          _ = _ := by ring
      have h2 : A ≤ 216 * (K0 + 9) * (x * y ^ 3) := a4.trans (by
        have : y ^ 2 ≤ x * y ^ 3 := by
          calc y ^ 2 = 1 * y ^ 2 := by ring
            _ ≤ _ := by gcongr <;> first | assumption | norm_num
        calc _ ≤ 216 * (K0 + 9) * y ^ 2 := by gcongr; norm_num
          _ ≤ _ := by gcongr)
      calc _ ≤ k * (216 * (K0 + 9) * (x * y ^ 3)) + 216 * (K0 + 9) * (x * y ^ 3) := by gcongr
        _ = _ := by rw [hC4]; ring
    have g2 : 2 * ((k + 1) * U) / R ≤ C5 * (x * y ^ 4 * T ^ 2 * e) := by
      rw [div_eq_mul_one_div, iR]
      calc _ ≤ 2 * ((k + 1) * (C3 * y ^ 3 * T ^ 2 * e)) * (54 * x * y) := by gcongr
        _ = _ := by rw [hC5]; ring
    have t2 : 24 * (k * (A / R) + A) * (2 * ((k + 1) * U) / R) ^ 2 ≤ 24 * C4 * C5 ^ 2 * (x ^ 3 * y ^ 11 * T ^ 4 * e ^ 2) := by
      calc _ ≤ 24 * (C4 * (x * y ^ 3)) * (C5 * (x * y ^ 4 * T ^ 2 * e)) ^ 2 := by gcongr
        _ = _ := by ring
    have w0' : 0 ≤ x ^ 3 * y ^ 11 * T ^ 4 * e ^ 2 := by positivity
    have CC' : C6 + 24 * C4 * C5 ^ 2 ≤ C := by linarith
    calc _ ≤ (C6 + 24 * C4 * C5 ^ 2) * (x ^ 3 * y ^ 11 * T ^ 4 * e ^ 2) := by linarith
      _ ≤ C * (x ^ 3 * y ^ 11 * T ^ 4 * e ^ 2) := by gcongr
      _ = _ := by ring

/-! ### Structural hypotheses from φ -/
section bridge
variable (φ : DS) (θ : ℝ)
noncomputable def mu : ℂ := Complex.exp ((θ / 2 : ℝ) * Complex.I)
noncomputable def ka : ℂ := 1 / (2 * (Real.cos (θ / 2) : ℝ))
/-- v(T) = m(T,T)/(2c₀) -/
noncomputable def vS : PowerSeries ℂ := PowerSeries.mk fun N => ∑ p ∈ antidiagonal N, cf (mS φ θ) p

theorem mu_zpow (n : ℤ) : mu θ ^ n = Complex.exp (((n * (θ / 2) : ℝ)) * Complex.I) := by
  rw [mu, ← Complex.exp_int_mul]; congr 1; push_cast; ring
theorem mm_eq : mm (ka θ) (mu θ) φ = mS φ θ := ext_cf fun p => by
  rw [mm, kk, cf_K_mul, cf_add, cf_rot, cf_rot, inv_zpow', mu_zpow, mu_zpow, mS, cf_ofCf, ka]
  have e : ((Real.cos (((p.1 : ℝ) - p.2) * (θ / 2)) : ℝ) : ℂ) =
      (Complex.exp (((((p.1 : ℤ) - p.2 : ℤ) * (θ / 2) : ℝ)) * Complex.I) +
        Complex.exp ((((-((p.1 : ℤ) - p.2) : ℤ) * (θ / 2) : ℝ)) * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]; congr 3 <;> push_cast <;> ring
  rw [e]; ring
theorem dm_eq : dm (mu θ) φ = dS φ θ := ext_cf fun p => by
  rw [dm, ll, cf_K_mul, cf_sub, cf_rot, cf_rot, inv_zpow', mu_zpow, mu_zpow, dS, cf_ofCf]
  have e : ((Real.sin (((p.1 : ℝ) - p.2) * (θ / 2)) : ℝ) : ℂ) =
      (Complex.exp ((((-((p.1 : ℤ) - p.2) : ℤ) * (θ / 2) : ℝ)) * Complex.I) -
        Complex.exp (((((p.1 : ℤ) - p.2 : ℤ) * (θ / 2) : ℝ)) * Complex.I)) * Complex.I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]; congr 4 <;> push_cast <;> ring
  rw [e]
  linear_combination (cf φ p * (Complex.exp ((((-((p.1 : ℤ) - p.2) : ℤ) * (θ / 2) : ℝ)) * Complex.I) -
    Complex.exp (((((p.1 : ℤ) - p.2 : ℤ) * (θ / 2) : ℝ)) * Complex.I)) / 2) * Complex.I_sq
theorem CC_eq (h : Ord 1 φ) : CC (mu θ) φ = eS φ θ := by
  have hd : Ord 1 (dS φ θ) := by rw [← dm_eq]; exact dm_ord h
  rw [CC, dm_eq, eS]
  refine ext_cf fun p => ?_
  have a := comp_part hd cosc (2 * (p.1 + p.2 + 1)) p (by omega)
  rw [cf_sub, sub_eq_zero] at a
  rw [a, cosS, cf_ofCf, part, sum_double, cf_sum]
  refine sum_congr rfl fun i _ => ?_
  have o : coeff (2 * i + 1) cosc = 0 := by
    rw [cosc, coeff_mk, (odd_two_mul_add_one i).neg_pow, add_neg_cancel, zero_div]
  have ev : coeff (2 * i) cosc = (-1) ^ i / ((2 * i).factorial : ℂ) := by
    rw [cosc, coeff_mk, (even_two_mul i).neg_pow, pow_mul, Complex.I_sq]; ring
  rw [cf_add, cf_K_mul, cf_K_mul, o, ev, zero_mul, add_zero]

set_option maxHeartbeats 1600000 in
/-- Only the inequalities remain as hypotheses: symmetry, parity and v(ζ)=m follow from φ. -/
theorem good_of_phi {q : PowerSeries ℂ} {ρ ε K0 r : ℝ} {h0 w0 : ℂ} (hθ : Real.cos (θ / 2) ≠ 0) (hs : Sym φ) (ho : OddS φ)
    (h10 : cf φ (1, 0) = 1) (hq : EvenQ q) (hρ : 0 < ρ) (hε : 0 ≤ ε) (small : 400 * ε ≤ 1)
    (z1 : ∑' N : ℕ, ∑ p ∈ antidiagonal (N + 2), ‖cf (zS φ θ) p‖ₑ * ENNReal.ofReal (ρ ^ (N + 1) * ((N : ℝ) + 3) ^ 3)
      ≤ ENNReal.ofReal ε)
    (e1 : ∑' N : ℕ, ∑ p ∈ antidiagonal (N + 1), ‖cf (eS φ θ) p‖ₑ * ENNReal.ofReal (ρ ^ (N + 1) * ((N : ℝ) + 2) ^ 3)
      ≤ ENNReal.ofReal ε)
    (dv : n1 ρ (dd (vS φ θ) - 1) ≤ ENNReal.ofReal (1 / 2)) (f1 : nm ρ φ ≤ ENNReal.ofReal 1)
    (fz : nm ρ (dz φ - 1) ≤ ENNReal.ofReal (1 / 2)) (K0p : 0 ≤ K0) (qK : n1 ρ (q.subst (vS φ θ)) ≤ ENNReal.ofReal K0)
    (h0n : h0 ≠ 0) (w0n : w0 ≠ 0) (hc : nm r (hh (ka θ) (mu θ) q φ - K h0) ≤ ENNReal.ofReal (‖h0‖ / 4))
    (wc : nm r (Wr (mu θ * mu θ) (hh (ka θ) (mu θ) q φ) (dz φ) (dw φ) - K w0) ≤ ENNReal.ofReal (‖w0‖ / 4)) :
    Good (ka θ) (mu θ) (vS φ θ) (zS φ θ) q φ ρ ε K0 h0 w0 r := by
  have ford : Ord 1 φ := fun p hp => ho p (by rw [show p.1 + p.2 = 0 by omega]; simp)
  have ad := adapted_of_phi φ θ hθ hs ho h10 hρ hε z1 e1
  have modd : OddS (mS φ θ) := fun p hp => by simp [mS, ho p hp]
  have mord : Ord 1 (mS φ θ) := fun p hp => modd p (by rw [show p.1 + p.2 = 0 by omega]; simp)
  have vodd : ∀ i, Even i → coeff i (vS φ θ) = 0 := fun i hi => by
    rw [vS, coeff_mk]; exact sum_eq_zero fun p hp => modd p (by rw [HasAntidiagonal.mem_antidiagonal.mp hp]; exact hi)
  have c0 : ((Real.cos (θ / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hθ
  have h01 : cf φ (0, 1) = 1 := by rw [← h10]; exact hs (1, 0)
  have v1 : coeff 1 (vS φ θ) = 1 := by
    rw [vS, coeff_mk]
    have : antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} := by decide
    rw [this, sum_pair (by decide)]
    simp only [mS, cf_ofCf, h10, h01]
    rw [show (((0 : ℕ) : ℝ) - (1 : ℕ)) * (θ / 2) = -(θ / 2) by push_cast; ring, Real.cos_neg,
      show (((1 : ℕ) : ℝ) - (0 : ℕ)) * (θ / 2) = θ / 2 by push_cast; ring]
    field_simp; norm_num
  have zord : Ord 1 (zS φ θ) := zeta_ord mord
  have vz : comp (vS φ θ) (zS φ θ) = mm (ka θ) (mu θ) φ := by
    rw [mm_eq]
    refine eq_of_ord fun D => ?_
    have a := (comp_part zord (vS φ θ) (D + 2)).mono (show D ≤ D + 2 by omega)
    have b := (zeta_eq (u := fun N => ∑ p ∈ antidiagonal N, cf (mS φ θ) p) mord D).mono (show D ≤ D + 2 by omega)
    refine a.trans ?_
    have : part (D + 2) (vS φ θ) (zS φ θ) = zS φ θ + ∑ N ∈ range D,
        sc (∑ p ∈ antidiagonal (N + 2), cf (mS φ θ) p) (zS φ θ ^ (N + 2)) := by
      rw [part, sum_range_succ', sum_range_succ', vodd 0 (by simp), v1, K_one, show K (0 : ℂ) = 0 by simp [K]]
      rw [zero_mul, add_zero, one_mul, zero_add, pow_one, add_comm]
      congr 1
      exact sum_congr rfl fun N _ => by rw [vS, coeff_mk]; rfl
    rw [this]; exact b
  refine ⟨by rw [CC_eq φ θ ford]; exact ad, small, zord, vz, vodd 0 (by simp), v1, vodd, dv, ford, ?_, ?_, f1, fz, hq, K0p, qK,
    h0n, w0n, hc, wc⟩
  · exact ext_cf fun p => by rw [cf_sw]; exact hs p
  · refine ext_cf fun p => ?_
    rw [par, cf_mult, cf_neg]
    rcases Nat.even_or_odd (p.1 + p.2) with h | h
    · rw [ho p h]; simp
    · rw [h.neg_one_pow]; ring
end bridge

end Treschev
