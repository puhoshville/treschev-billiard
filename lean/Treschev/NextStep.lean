import Treschev.Next
set_option linter.deprecated false

/-! # The passage to the next step, assembled. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

variable {θ K1 : ℝ} {N0 : ℕ} {h0 w0 : ℂ}

/-- extra facts carried by the state -/
theorem St.zord {q φ ρ t} (s : St θ N0 K1 h0 w0 q φ ρ t) : Ord 1 φ ∧ Ord 1 (zS φ θ) := by
  have ford : Ord 1 φ := fun p hp => s.odd p (by rw [show p.1 + p.2 = 0 by omega]; simp)
  refine ⟨ford, zeta_ord ?_⟩
  rw [← mm_eq]; exact mm_ord ford

set_option maxHeartbeats 1600000 in
theorem vz_of_phi {φ : DS} (hθ : Real.cos (θ / 2) ≠ 0) (hs : Sym φ) (ho : OddS φ) (h10 : cf φ (1, 0) = 1) :
    comp (vS φ θ) (zS φ θ) = mm (ka θ) (mu θ) φ ∧ coeff 0 (vS φ θ) = 0 := by
  have modd : OddS (mS φ θ) := fun p hp => by simp [mS, ho p hp]
  have mord : Ord 1 (mS φ θ) := fun p hp => modd p (by rw [show p.1 + p.2 = 0 by omega]; simp)
  have vodd : coeff 0 (vS φ θ) = 0 := by
    rw [vS, coeff_mk]; exact sum_eq_zero fun p hp => modd p (by rw [HasAntidiagonal.mem_antidiagonal.mp hp]; simp)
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
  refine ⟨?_, vodd⟩
  rw [mm_eq]
  refine eq_of_ord fun D => ?_
  have a := (comp_part zord (vS φ θ) (D + 2)).mono (show D ≤ D + 2 by omega)
  have b := (zeta_eq (u := fun N => ∑ p ∈ antidiagonal N, cf (mS φ θ) p) mord D).mono (show D ≤ D + 2 by omega)
  refine a.trans ?_
  have : part (D + 2) (vS φ θ) (zS φ θ) = zS φ θ + ∑ N ∈ range D,
      sc (∑ p ∈ antidiagonal (N + 2), cf (mS φ θ) p) (zS φ θ ^ (N + 2)) := by
    rw [part, sum_range_succ', sum_range_succ', vodd, v1, K_one, show K (0 : ℂ) = 0 by simp [K]]
    rw [zero_mul, add_zero, one_mul, zero_add, pow_one, add_comm]
    congr 1
    exact sum_congr rfl fun N _ => by rw [vS, coeff_mk]; rfl
  rw [this]; exact b

set_option maxHeartbeats 3200000 in
/-- **All hypotheses survive one step.** D depends only on θ, K1, h0. -/
theorem next_core (hθ : Real.cos (θ / 2) ≠ 0) (hK : 0 ≤ K1) (h00 : h0 ≠ 0) (w00 : w0 ≠ 0) (hN : 2 ≤ N0) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (q dq : PowerSeries ℂ) (φ u : DS) (ρ t δ e ω : ℝ), St θ N0 K1 h0 w0 q φ ρ t →
      400 * t ≤ 1 → 4 * t ≤ ‖h0‖ → 4 * t ≤ ‖w0‖ → 0 < δ → 8 * δ ≤ 1 → ρ ≤ 1 → 0 ≤ e → 0 ≤ ω →
      EvenQ dq → sw u = u → par u = -u → Ord N0 u → (∀ i < N0 + 1, coeff i dq = 0) →
      n1 ρ (PowerSeries.subst (vS φ θ) dq) ≤ ENNReal.ofReal (9 * ρ * e) →
      nm (ρ * Real.exp (-(5 * δ))) u ≤ ENNReal.ofReal ω →
      D * (ρ⁻¹ ^ 3 * δ⁻¹ ^ 10 * (ω + δ⁻¹ ^ 3 * e)) ≤ 1 →
      St θ N0 K1 h0 w0 (q + dq) (φ + u) (ρ * Real.exp (-(8 * δ))) (t + D * (ρ⁻¹ ^ 3 * δ⁻¹ ^ 10 * (ω + δ⁻¹ ^ 3 * e))) := by
  set k := ‖ka θ‖ with hk
  have k0 : 0 ≤ k := norm_nonneg _
  set a := ‖h0‖
  have a0 : 0 ≤ a := norm_nonneg _
  set A0 := K1 + 10 with hA0
  have A00 : 0 ≤ A0 := by positivity
  set C2 := 3 * (104976 * k ^ 2 + 36) with hC2
  set d6 := 9 + 108 * A0 * k with hd6
  set d7 := C2 + 216 * (k + 1) * (139968 * k ^ 2 + 24) * A0 with hd7
  set d8 := 72 * (a + 2) + 9 / 2 * d7 with hd8
  set d9 := 256 * 26244 * 80 * k ^ 2 with hd9
  have p2 : 0 ≤ C2 := by positivity
  have p6 : 0 ≤ d6 := by positivity
  have p7 : 0 ≤ d7 := by positivity
  have p8 : 0 ≤ d8 := by positivity
  have p9 : 0 ≤ d9 := by positivity
  set D := 600 + 60000 * k + 432 * (k + 1) + d6 + d7 + d8 + d9 with hD
  refine ⟨D, by linarith, ?_⟩
  intro q dq φ u ρ t δ e ω s t1 t2 t3 hδ hδ8 hρ1 he hω dev us up uo dc dn nu hs
  have hδ1 : δ ≤ 1 := by linarith
  have ρ0 := s.pos
  have t0 := s.t0
  set x := ρ⁻¹ with hx
  set y := δ⁻¹ with hy
  have x1 : 1 ≤ x := one_le_inv_iff₀.mpr ⟨ρ0, hρ1⟩
  have y1 : 1 ≤ y := one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩
  have x0 : 0 < x := by linarith
  have y0 : 0 < y := by linarith
  have eρ : ρ = 1 / x := by rw [hx]; simp
  have eδ : δ = 1 / y := by rw [hy]; simp
  set Ω := x ^ 3 * y ^ 10 * (ω + y ^ 3 * e) with hΩ
  have Ω0 : 0 ≤ Ω := by positivity
  have fit : ∀ d, 0 ≤ d → d ≤ D → d * Ω ≤ 1 := fun d _ h => (mul_le_mul_of_nonneg_right h Ω0).trans hs
  have inc : ∀ d, d ≤ D → d * Ω ≤ D * Ω := fun d h => mul_le_mul_of_nonneg_right h Ω0
  have mon : ∀ i j, i ≤ 3 → j ≤ 10 → x ^ i * y ^ j * ω ≤ Ω := fun i j hi hj => by
    have : ω ≤ ω + y ^ 3 * e := by have : 0 ≤ y ^ 3 * e := by positivity
                                   linarith
    rw [hΩ]
    exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ x1 hi) (pow_le_pow_right₀ y1 hj) (by positivity) (by positivity)) this hω
      (by positivity)
  have mone : ∀ i j, i ≤ 3 → j ≤ 13 → x ^ i * y ^ j * e ≤ Ω := fun i j hi hj => by
    calc _ ≤ x ^ 3 * y ^ 13 * e := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ x1 hi) (pow_le_pow_right₀ y1 hj) (by positivity) (by positivity)) he
      _ = x ^ 3 * y ^ 10 * (y ^ 3 * e) := by ring
      _ ≤ _ := by rw [hΩ]; gcongr; linarith
  have ωΩ : ω ≤ Ω := by simpa using mon 0 0 (by omega) (by omega)
  have eΩ : e ≤ Ω := by simpa using mone 0 0 (by omega) (by omega)
  have Ω1 : 600 * Ω ≤ 1 := fit 600 (by norm_num) (by linarith)
  have ω1 : ω ≤ 1 / 600 := by linarith
  have e1 : e ≤ 1 := by linarith
  have le : ∀ {x y : ℝ}, x ≤ y → ENNReal.ofReal x ≤ ENNReal.ofReal y := ENNReal.ofReal_le_ofReal
  -- radii
  have E1 : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have E0 := Real.exp_pos (-δ)
  have E8 : 1 / 3 ≤ Real.exp (-(8 * δ)) := by
    calc (1 / 3 : ℝ) ≤ Real.exp (-1) := by
          rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  set r5 := ρ * Real.exp (-(5 * δ)) with hr5
  set E := Real.exp (-δ) with hE
  have ee : ∀ c d : ℝ, c = d + 1 → ρ * Real.exp (-(d * δ)) * E = ρ * Real.exp (-(c * δ)) := fun c d h => by
    rw [hE, mul_assoc, ← Real.exp_add, h]; congr 2; ring
  have r50 : 0 < r5 := by positivity
  have r8e : r5 * E * E * E = ρ * Real.exp (-(8 * δ)) := by rw [hr5, ee 6 5 (by norm_num), ee 7 6 (by norm_num), ee 8 7 (by norm_num)]
  have l6 : r5 * E ≤ r5 := mul_le_of_le_one_right r50.le E1
  have l7 : r5 * E * E ≤ r5 * E := mul_le_of_le_one_right (by positivity) E1
  have l8 : r5 * E * E * E ≤ r5 * E * E := mul_le_of_le_one_right (by positivity) E1
  have l52 : r5 ≤ ρ * E * E := by
    rw [hr5, hE, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ρ0.le
  have l2 : ρ * E * E ≤ ρ * E := mul_le_of_le_one_right (by positivity) E1
  have l1 : ρ * E ≤ ρ := mul_le_of_le_one_right ρ0.le E1
  have l5 : r5 ≤ ρ := l52.trans (l2.trans l1)
  have rr8 : ρ / 3 ≤ r5 * E * E * E := by rw [r8e]; nlinarith
  have inv3 : ∀ r, r5 * E * E * E ≤ r → 1 / r ≤ 3 * x := fun r hr => by
    have h1 : ρ / 3 ≤ r := rr8.trans hr
    calc 1 / r ≤ 1 / (ρ / 3) := one_div_le_one_div_of_le (by positivity) h1
      _ = 3 * x := by rw [eρ]; field_simp
  -- structure
  obtain ⟨ford, zo⟩ := s.zord
  obtain ⟨vz, v0⟩ := vz_of_phi hθ s.sym s.odd s.one
  have uS : Sym u := fun p => by rw [← cf_sw, us]
  have uO : OddS u := fun p hp => by
    have := congrArg (fun F => cf F p) up
    simp only [par, cf_mult, cf_neg, hp.neg_one_pow, one_mul] at this
    have h2 : (2 : ℂ) * cf u p = 0 := by linear_combination this
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have sym' : Sym (φ + u) := fun p => by rw [cf_add, cf_add, s.sym p, uS p]
  have odd' : OddS (φ + u) := fun p hp => by rw [cf_add, s.odd p hp, uO p hp, add_zero]
  have one' : cf (φ + u) (1, 0) = 1 := by rw [cf_add, s.one, uo (1, 0) (by simp only; omega), add_zero]
  have uo1 : Ord 1 u := uo.mono (by omega)
  obtain ⟨vz', v0'⟩ := vz_of_phi hθ sym' odd' one'
  have ford' : Ord 1 (φ + u) := ford.add uo1
  have zo' : Ord 1 (zS (φ + u) θ) := zeta_ord (by rw [← mm_eq]; exact mm_ord ford')
  have G := s.good hθ hK h00 w00 t1 t2 t3 le_rfl
  have nf1 : nm ρ φ ≤ ENNReal.ofReal 1 := s.f.trans (le (by linarith))
  -- derivatives of u
  have i5 := inv3 r5 (l8.trans (l7.trans l6))
  have ndu : nm (r5 * E) (dz u) ≤ ENNReal.ofReal (9 * (x * y * ω)) := by
    refine (dz_bound r5 u δ r50 hδ hδ1).trans ((mul_le_mul' le_rfl nu).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine le ?_
    have : 3 / (r5 * δ) = 3 * (1 / r5) * y := by rw [eδ]; field_simp
    rw [this]; calc _ ≤ 3 * (3 * x) * y * ω := by gcongr
      _ = _ := by ring
  have nvu := n1_vS (θ := θ) u hω nu
  rw [← hk] at nvu
  have ndv : n1 (r5 * E) (dd (vS u θ)) ≤ ENNReal.ofReal (9 * k * (x * y * ω)) := by
    refine (n1_dd r50 hδ hδ1 _).trans ((mul_le_mul' le_rfl nvu).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine le ?_
    have : 3 / (r5 * δ) = 3 * (1 / r5) * y := by rw [eδ]; field_simp
    rw [this]; calc _ ≤ 3 * (3 * x) * y * (k * ω) := by gcongr
      _ = _ := by ring
  have m11 : x * y * ω ≤ Ω := by simpa using mon 1 1 (by omega) (by omega)
  have dvn : n1 (r5 * E) (dd (vS (φ + u) θ) - 1) ≤ ENNReal.ofReal (t + 9 * k * Ω) := by
    rw [vS_add, dd_add, show dd (vS φ θ) + dd (vS u θ) - 1 = (dd (vS φ θ) - 1) + dd (vS u θ) by ring]
    exact (n1_add ((n1_mono (l6.trans l5) _).trans s.dv) ndv t0 (by positivity)).trans (le (by gcongr))
  -- ζ
  have fk : 60000 * k * Ω ≤ 1 := fit _ (by positivity) (by linarith)
  have ad5 := G.ad.mono r50 l5
  have dV2 : n1 (r5 * E) (dd (vS (φ + u) θ) - 1) ≤ ENNReal.ofReal (1 / 2) := dvn.trans (le (by
    have : 0 ≤ k * Ω := by positivity
    linarith))
  have zst := zeta_stable (φ := φ) (u := u) (k := k) (x := x) (y := y) rfl r50 hδ hδ1 rfl i5 x0 ad5 t1 zo zo' vz vz' v0
    ((nm_mono ρ l5 _).trans nf1) hω nu (by linarith) dV2
    (by have := mon 1 5 (by omega) (by omega); rw [pow_one] at this
        have h2 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 25920 * k)
        have : 0 ≤ k * Ω := by positivity
        linarith)
    (by have := mon 2 10 (by omega) (by omega)
        have h2 := mul_le_mul_of_nonneg_left this p9
        have := fit d9 p9 (by linarith)
        rw [hd9] at h2 this; linarith)
  have zinc : wz (r5 * E * E * E) (zS (φ + u) θ - zS φ θ) ≤ ENNReal.ofReal (58320 * k * Ω) := by
    refine (wz_nm (by positivity) hδ hδ1 _).trans ((mul_le_mul' le_rfl zst).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine le ?_
    have : 243 / (r5 * E * E * δ ^ 3) = 243 * (1 / (r5 * E * E)) * y ^ 3 := by rw [eδ]; field_simp
    rw [this]
    calc _ ≤ 243 * (3 * x) * y ^ 3 * (80 * y ^ 4 * (k * ω)) := by gcongr; exact inv3 _ l8
      _ = 58320 * k * (x ^ 1 * y ^ 7 * ω) := by ring
      _ ≤ _ := by gcongr; exact mon 1 7 (by omega) (by omega)
  -- cos d
  have nd : nm ρ (dm (mu θ) φ) ≤ ENNReal.ofReal 1 := nm_dm mu_norm zero_le_one nf1
  have nβ := nm_dm (mu_norm (θ := θ)) hω nu
  have cinc : nm r5 (eS (φ + u) θ - eS φ θ) ≤ ENNReal.ofReal (2 * 3 * ω) := by
    rw [← CC_eq _ _ ford', ← CC_eq _ _ ford, CC, CC, dm_add]
    exact (rem_bounds (dm_ord ford) (dm_ord uo1) (by norm_num) one_pos
      (tay_exp (dm_ord ford) ((nm_mono ρ l5 _).trans nd) _ cos_coef) hω nβ (by linarith) (s := ω) (by rw [div_one])).1
  have cinc2 : we (r5 * E) (eS (φ + u) θ - eS φ θ) ≤ ENNReal.ofReal (486 * Ω) := by
    refine (we_nm r50 hδ hδ1 _).trans ((mul_le_mul' le_rfl cinc).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine le ?_
    have : 81 / δ ^ 3 = 81 * y ^ 3 := by rw [eδ]; field_simp
    rw [this]
    calc _ = 486 * (x ^ 0 * y ^ 3 * ω) := by ring
      _ ≤ _ := by gcongr; exact mon 0 3 (by omega) (by omega)
  -- q
  have hsv : HasSubst (vS φ θ) := HasSubst.of_constantCoeff_zero' (by simpa using v0)
  have v0u : coeff 0 (vS u θ) = 0 := by
    have := v0'; rw [vS_add, map_add, v0, zero_add] at this; exact this
  have ρe : ρ * e ≤ e := mul_le_of_le_one_left he hρ1
  have nq : n1 ρ (PowerSeries.subst (vS φ θ) (q + dq)) ≤ ENNReal.ofReal (K1 + t + 9 * e) := by
    rw [subst_add hsv]
    exact (n1_add s.qK dn (by linarith) (by positivity)).trans (le (by linarith))
  have nqA : n1 ρ (PowerSeries.subst (vS φ θ) (q + dq)) ≤ ENNReal.ofReal A0 := nq.trans (le (by linarith))
  have fk1 : 432 * (k + 1) * Ω ≤ 1 := fit _ (by positivity) (by linarith)
  have R108 : (k + 1) * ω ≤ ρ * δ / 54 / 8 := by
    have h2 := mul_le_mul_of_nonneg_left (mon 1 1 (by omega) (by omega)) (by positivity : 0 ≤ 432 * (k + 1))
    have h3 : 432 * (k + 1) * (x ^ 1 * y ^ 1 * ω) ≤ 1 := h2.trans fk1
    have h4 : (k + 1) * ω = (432 * (k + 1) * (x ^ 1 * y ^ 1 * ω)) * (ρ * δ / 54 / 8) := by rw [eρ, eδ]; first | (field_simp; done) | (field_simp; ring)
    rw [h4]; exact mul_le_of_le_one_left (by positivity) h3
  have kω : k * ω ≤ (k + 1) * ω := by linarith
  have Rp : 0 < ρ * δ / 54 := by positivity
  have qn : n1 r5 (PowerSeries.subst (vS (φ + u) θ) (q + dq)) ≤ ENNReal.ofReal (K1 + (t + d6 * Ω)) := by
    rw [vS_add]
    refine (subst_stable ρ0 hδ hδ1 (q + dq) (vS φ θ) (vS u θ) v0 v0u G.dv (by linarith) nq (l52.trans l2) (by positivity) nvu
      (by linarith)).trans (le ?_)
    have h1 : k * ω / (ρ * δ / 54) = 54 * k * (x ^ 1 * y ^ 1 * ω) := by rw [eρ, eδ]; field_simp
    rw [h1]
    have h2 : 2 * (K1 + t + 9 * e) * (54 * k * (x ^ 1 * y ^ 1 * ω)) ≤ 2 * A0 * (54 * k * Ω) := by
      have := mon 1 1 (by omega) (by omega)
      have : K1 + t + 9 * e ≤ A0 := by linarith
      gcongr
    rw [hd6]; linarith
  -- h
  have R1 : ρ * δ / 54 ≤ 1 := by have : ρ * δ ≤ 1 := mul_le_one₀ hρ1 hδ.le hδ1
                                 linarith
  have t4 : t ≤ 1 / 4 := by linarith
  have T1 : Tay r5 (4 / δ ^ 2 * (9 * ρ * e)) (ρ * δ / 54) dq (mm (ka θ) (mu θ) φ) := fun j => by
    have := tay_of_adapted G.ad t4 hδ hδ1 (by positivity) dq _ v0 zo G.dv dn j
    rw [vz] at this; exact (nm_mono _ l52 _).trans this
  have T2 : Tay r5 (4 / δ ^ 2 * A0) (ρ * δ / 54) (q + dq) (mm (ka θ) (mu θ) φ) := fun j => by
    have := tay_of_adapted G.ad t4 hδ hδ1 A00 (q + dq) _ v0 zo G.dv nqA j
    rw [vz] at this; exact (nm_mono _ l52 _).trans this
  have nd5 := (nm_mono ρ l5 _).trans nd
  have h1 := h_bound (κ := ka θ) mu_norm (by positivity) Rp T1 nd5 ford
  have h2 := h_incr (κ := ka θ) mu_norm ford uo1 (by positivity) Rp R1 T2 nd5 hω nu (by rw [← hk]; exact R108)
  rw [← hk] at h1 h2
  set φh := hh (ka θ) (mu θ) q φ with hφh
  have dh : nm r5 (hh (ka θ) (mu θ) (q + dq) (φ + u) - φh) ≤ ENNReal.ofReal (d7 * Ω) := by
    have e3 : hh (ka θ) (mu θ) (q + dq) (φ + u) - φh =
        hh (ka θ) (mu θ) dq φ + (hh (ka θ) (mu θ) (q + dq) (φ + u) - hh (ka θ) (mu θ) (q + dq) φ) := by
      rw [hh_add_q s.zord.1 q dq]; ring
    rw [e3]
    refine (badd h1 h2 (by positivity) (by positivity)).trans (le ?_)
    have g1 : 3 * (k ^ 2 * (4 / δ ^ 2 * (9 * ρ * e) / (ρ * δ / 54) ^ 2) + 4 / δ ^ 2 * (9 * ρ * e)) ≤ C2 * Ω := by
      have a1 : 4 / δ ^ 2 * (9 * ρ * e) / (ρ * δ / 54) ^ 2 = 104976 * (x ^ 1 * y ^ 4 * e) := by rw [eρ, eδ]; first | (field_simp; done) | (field_simp; ring)
      have a2 : 4 / δ ^ 2 * (9 * ρ * e) ≤ 36 * (x ^ 0 * y ^ 2 * e) := by
        have : 4 / δ ^ 2 * (9 * ρ * e) = 36 * y ^ 2 * (ρ * e) := by rw [eδ]; first | (field_simp; done) | (field_simp; ring)
        rw [this]; calc _ ≤ 36 * y ^ 2 * e := by gcongr
          _ = _ := by ring
      have b1 := mone 1 4 (by omega) (by omega)
      have b2 := mone 0 2 (by omega) (by omega)
      rw [a1]
      have b3 := a2.trans (mul_le_mul_of_nonneg_left b2 (by norm_num : (0 : ℝ) ≤ 36))
      have b4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b1 (by norm_num : (0 : ℝ) ≤ 104976)) (sq_nonneg k)
      calc _ ≤ 3 * (k ^ 2 * (104976 * Ω) + 36 * Ω) := mul_le_mul_of_nonneg_left (add_le_add b4 b3) (by norm_num)
        _ = _ := by rw [hC2]; ring
    have g2 : (12 * k ^ 2 * (4 / δ ^ 2 * A0 / (ρ * δ / 54) ^ 2) + 6 * (4 / δ ^ 2 * A0)) * (4 * ((k + 1) * ω) / (ρ * δ / 54)) ≤
        216 * (k + 1) * (139968 * k ^ 2 + 24) * A0 * Ω := by
      have a1 : 4 / δ ^ 2 * A0 / (ρ * δ / 54) ^ 2 = 11664 * A0 * (x ^ 2 * y ^ 4) := by rw [eρ, eδ]; first | (field_simp; done) | (field_simp; ring)
      have a2 : 4 / δ ^ 2 * A0 ≤ 4 * A0 * (x ^ 2 * y ^ 4) := by
        have : 4 / δ ^ 2 * A0 = 4 * A0 * (1 * y ^ 2) := by rw [eδ]; field_simp
        rw [this]
        have := one_le_pow₀ x1 (n := 2)
        have := pow_le_pow_right₀ y1 (show 2 ≤ 4 by omega)
        gcongr
      have a3 : 4 * ((k + 1) * ω) / (ρ * δ / 54) = 216 * (k + 1) * (x * y * ω) := by rw [eρ, eδ]; first | (field_simp; done) | (field_simp; ring)
      rw [a1, a3]
      calc _ ≤ (12 * k ^ 2 * (11664 * A0 * (x ^ 2 * y ^ 4)) + 6 * (4 * A0 * (x ^ 2 * y ^ 4))) * (216 * (k + 1) * (x * y * ω)) := by gcongr
        _ = 216 * (k + 1) * (139968 * k ^ 2 + 24) * A0 * (x ^ 3 * y ^ 5 * ω) := by ring
        _ ≤ _ := by gcongr; exact mon 3 5 (by omega) (by omega)
    rw [hd7]; linarith
  have hnew : nm r5 (hh (ka θ) (mu θ) (q + dq) (φ + u) - K h0) ≤ ENNReal.ofReal (t + d7 * Ω) := by
    rw [show hh (ka θ) (mu θ) (q + dq) (φ + u) - K h0 = (φh - K h0) + (hh (ka θ) (mu θ) (q + dq) (φ + u) - φh) by ring]
    exact badd ((nm_mono ρ l5 _).trans s.h) dh t0 (by positivity)
  have hsize : nm r5 (hh (ka θ) (mu θ) (q + dq) (φ + u)) ≤ ENNReal.ofReal (a + 2) := by
    refine (bnear hnew (by positivity)).trans (le ?_)
    have := fit d7 p7 (by linarith); linarith
  -- Wronskian
  have fw : sw (dz φ) = dw φ := by rw [dz_sw, sw_sw, show sw φ = φ from ext_cf fun p => by rw [cf_sw]; exact s.sym p]
  have fwu : sw (dz u) = dw u := by rw [dz_sw, sw_sw, us]
  have dza : dz (φ + u) - dz φ = dz u := by rw [der_dz.add]; ring
  have dwa : dw (φ + u) - dw φ = dw u := by rw [der_dw.add]; ring
  have near : nm ρ (dz φ) ≤ ENNReal.ofReal (3 / 2) := by
    have := G.fz; rw [← K_one] at this
    exact (bnear this (by norm_num)).trans (le (by rw [norm_one]; norm_num))
  have near' : nm ρ (dw φ) ≤ ENNReal.ofReal (3 / 2) := by rw [← fw, nm_sw]; exact near
  have l6ρ := l6.trans l5
  have d9' : 9 * (x * y * ω) ≤ 1 / 2 := by linarith
  have ndw : nm (r5 * E) (dw u) ≤ ENNReal.ofReal (9 * (x * y * ω)) := by rw [← fwu, nm_sw]; exact ndu
  have nb' : nm (r5 * E) (dw (φ + u)) ≤ ENNReal.ofReal 2 := by
    rw [der_dw.add]
    exact (badd ((nm_mono ρ l6ρ _).trans near') ndw (by norm_num) (by positivity)).trans (le (by linarith))
  have wd := W_incr (lam := mu θ * mu θ) (d := 9 * (x * y * ω)) (by rw [norm_mul, mu_norm, one_mul]) (by positivity : 0 ≤ a + 2) (by positivity)
    (by positivity : 0 ≤ d7 * Ω) ((nm_mono r5 l6 _).trans hsize) ((nm_mono r5 l6 _).trans dh)
    ((nm_mono ρ l6ρ _).trans near) ((nm_mono ρ l6ρ _).trans near') nb' (by rw [dza]; exact ndu) (by rw [dwa]; exact ndw)
  have wnew : nm (r5 * E) (Wr (mu θ * mu θ) (hh (ka θ) (mu θ) (q + dq) (φ + u)) (dz (φ + u)) (dw (φ + u)) - K w0) ≤
      ENNReal.ofReal (t + d8 * Ω) := by
    rw [show ∀ X : DS, X - K w0 = (Wr (mu θ * mu θ) φh (dz φ) (dw φ) - K w0) + (X - Wr (mu θ * mu θ) φh (dz φ) (dw φ)) from
      fun X => by ring]
    refine (badd ((nm_mono ρ l6ρ _).trans s.w) wd t0 (by positivity)).trans (le ?_)
    have : (a + 2) * (8 * (9 * (x * y * ω))) ≤ (a + 2) * (8 * (9 * Ω)) := by gcongr
    rw [hd8]; linarith
  -- assembly
  rw [← r8e]
  have r80 : 0 < r5 * E * E * E := by positivity
  have L6 := l8.trans l7
  have L5 := L6.trans l6
  have kΩ : 0 ≤ k * Ω := by positivity
  have fin : ∀ d, d ≤ D → ENNReal.ofReal (t + d * Ω) ≤ ENNReal.ofReal (t + D * Ω) := fun d h => le (by linarith [inc d h])
  refine ⟨sym', odd', one', fun i hi => by rw [map_add, s.qe i hi, dev i hi, add_zero], r80, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (wz_tri _ _ (zS φ θ)).trans ((add_le_add ((wz_mono r80.le (L5.trans l5) _).trans s.z) zinc).trans ?_)
    rw [← ENNReal.ofReal_add t0 (by positivity)]; exact fin _ (by linarith)
  · refine (we_tri _ _ (eS φ θ)).trans ((add_le_add ((we_mono r80.le (L5.trans l5) _).trans s.c) ((we_mono r80.le L6 _).trans cinc2)).trans ?_)
    rw [← ENNReal.ofReal_add t0 (by positivity)]; exact fin _ (by linarith)
  · exact (n1_mono L6 _).trans (dvn.trans (fin _ (by linarith)))
  · refine (nm_mono r5 L5 _).trans ((badd ((nm_mono ρ l5 _).trans s.f) nu t0 hω).trans (le ?_))
    have := inc 1 (by linarith); linarith
  · rw [show dz (φ + u) - 1 = (dz φ - 1) + dz u by rw [der_dz.add]; ring]
    refine (nm_mono _ L6 _).trans ((badd ((nm_mono ρ l6ρ _).trans s.fz) ndu t0 (by positivity)).trans (le ?_))
    have := inc 9 (by linarith); linarith
  · exact (n1_mono L5 _).trans (qn.trans (le (by linarith [inc d6 (by linarith)])))
  · exact (nm_mono _ L5 _).trans (hnew.trans (fin _ (by linarith)))
  · exact (nm_mono _ L6 _).trans (wnew.trans (fin _ (by linarith)))
  · have o1 := E_incr_ord (κ := ka θ) (μ := mu θ) (q := q + dq) ford uo1 uo
    have o2 : Ord N0 (EE (ka θ) (mu θ) (q + dq) φ) := by rw [EE_add_q s.zord.1]; exact s.ord.add (E_dq_ord s.zord.1 dc)
    have := o1.add o2; rwa [sub_add_cancel] at this

end Treschev
