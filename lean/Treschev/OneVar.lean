import Treschev.Comp
import Treschev.Main
set_option linter.deprecated false

/-! One-variable ℓ¹ norms, Cauchy estimates, and passage through the adapted coordinate ζ without loss of radius. -/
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
theorem n1_inv {r : ℝ} (g) (h : n1 r (g - 1) ≤ ENNReal.ofReal (1 / 2)) :
    ∃ g', g * g' = 1 ∧ n1 r g' ≤ ENNReal.ofReal 2 := by
  obtain ⟨G', h1, h2⟩ := exists_inv r (emb g) 1 one_ne_zero (by rw [K_one, ← map_one emb, ← map_sub, ← n1_emb]; simpa using h)
  refine ⟨PowerSeries.mk fun a => cf G' (a, 0), ?_, ?_⟩
  · ext n
    have := congrArg (fun F => cf F (n, 0)) h1
    have a0 : antidiagonal 0 = {((0, 0) : ℕ × ℕ)} := rfl
    simp only [cf_mul, cf_one, a0, sum_singleton, cf_emb, if_true] at this
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
    simp only [coeff_mk]; rw [this]; simp
  · rw [n1_emb]
    refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) (h2.trans (by simp))
    rw [cf_emb]; split_ifs with h0
    · rw [coeff_mk, show (p.1, 0) = p from Prod.ext rfl h0.symm]
    · simp

/-- **Cauchy estimates in the adapted coordinate**: all derivatives of q, read through v. -/
theorem iter_bound {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (q v : PowerSeries ℂ) (hv : coeff 0 v = 0)
    (hv' : n1 r (dd v - 1) ≤ ENNReal.ofReal (1 / 2)) (k : ℕ) :
    n1 (r * Real.exp (-δ)) ((dd^[k] q).subst v) ≤ ENNReal.ofReal (k.factorial * (54 / (r * δ)) ^ k) * n1 r (q.subst v) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Function.iterate_zero, id, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, ENNReal.ofReal_one, one_mul]
    exact n1_mono (mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.mpr (by linarith))) _
  have hs : HasSubst v := HasSubst.of_constantCoeff_zero' (by simpa using hv)
  obtain ⟨iv, hi, ni⟩ := n1_inv _ hv'
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set η := δ / k with hη
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1 := by rw [hη, div_le_one kp]; linarith
  have step : ∀ g : PowerSeries ℂ, (dd g).subst v = dd (g.subst v) * iv := fun g => by
    have : dd (g.subst v) = (dd g).subst v * dd v := by unfold dd; exact derivative_subst hs
    rw [this, mul_assoc, hi, mul_one]
  have main : ∀ j ≤ k, n1 (r * Real.exp (-(j * η))) ((dd^[j] q).subst v) ≤
      ENNReal.ofReal ((18 * k / (r * δ)) ^ j) * n1 r (q.subst v) := fun j hj => by
    induction j with
    | zero => simp
    | succ j ih =>
      have ij := ih (by omega)
      have jk : (j : ℝ) * η ≤ 1 := by
        have : (j : ℝ) ≤ k := by exact_mod_cast (by omega : j ≤ k)
        calc (j : ℝ) * η ≤ k * η := by gcongr
          _ = δ := by rw [hη]; field_simp
          _ ≤ 1 := hδ1
      set s := r * Real.exp (-(j * η)) with hsd
      have s0 : 0 < s := by positivity
      have jp : 0 ≤ (j : ℝ) * η := by positivity
      have sr : s ≤ r := mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.mpr (by linarith))
      have s3 : r / 3 ≤ s := by
        have : (1 / 3 : ℝ) ≤ Real.exp (-(j * η)) := by
          calc (1 / 3 : ℝ) ≤ Real.exp (-1) := by
                rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
            _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
        rw [hsd]; nlinarith
      have e : r * Real.exp (-(((j + 1 : ℕ) : ℝ) * η)) = s * Real.exp (-η) := by
        rw [hsd, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
      rw [e, Function.iterate_succ_apply', step]
      have sm : s * Real.exp (-η) ≤ r := (mul_le_of_le_one_right s0.le (Real.exp_le_one_iff.mpr (by linarith))).trans sr
      calc _ ≤ _ := n1_mul _ _ _
        _ ≤ (ENNReal.ofReal (3 / (s * η)) * (ENNReal.ofReal ((18 * k / (r * δ)) ^ j) * n1 r (q.subst v))) * ENNReal.ofReal 2 :=
            mul_le_mul' ((n1_dd s0 η0 η1 _).trans (mul_le_mul' le_rfl ij)) ((n1_mono sm _).trans ni)
        _ = ENNReal.ofReal (3 / (s * η) * (18 * k / (r * δ)) ^ j * 2) * n1 r (q.subst v) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]; ring
        _ ≤ _ := by
            gcongr
            have : 3 / (s * η) ≤ 9 * k / (r * δ) := by
              rw [hη, div_le_div_iff₀ (by positivity) (by positivity)]
              have : r * δ ≤ 3 * s * δ := by nlinarith
              calc 3 * (r * δ) ≤ 3 * (3 * s * δ) := by linarith
                _ = 9 * k * (s * (δ / k)) := by field_simp; ring
            calc _ ≤ 9 * k / (r * δ) * (18 * k / (r * δ)) ^ j * 2 := by gcongr
              _ = _ := by rw [pow_succ]; ring
  have fin := main k le_rfl
  rw [show (k : ℝ) * η = δ by rw [hη]; field_simp] at fin
  refine fin.trans ?_
  gcongr
  have kk : (k : ℝ) ^ k ≤ 3 ^ k * k.factorial := by
    have a := Real.pow_div_factorial_le_exp (k : ℝ) kp.le k
    rw [div_le_iff₀ (by exact_mod_cast k.factorial_pos)] at a
    refine a.trans ?_
    gcongr
    rw [show (k : ℝ) = k * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  calc (18 * (k : ℝ) / (r * δ)) ^ k = (k : ℝ) ^ k * (18 / (r * δ)) ^ k := by rw [← mul_pow]; congr 1; ring
    _ ≤ 3 ^ k * k.factorial * (18 / (r * δ)) ^ k := by gcongr
    _ = k.factorial * (54 / (r * δ)) ^ k := by
        rw [show (54 : ℝ) / (r * δ) = 3 * (18 / (r * δ)) by ring, mul_pow]; ring

variable {ζ e : DS} {ρ ε : ℝ}

theorem Adapted.mono (h : Adapted ζ e ρ ε) {r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) : Adapted ζ e r ε := by
  obtain ⟨a, b, c, d, f, g, i, j, z1, e1⟩ := h
  refine ⟨hr, b, c, d, f, g, i, j, le_trans ?_ z1, le_trans ?_ e1⟩
  · exact ENNReal.tsum_le_tsum fun N => sum_le_sum fun p _ => by gcongr
  · exact ENNReal.tsum_le_tsum fun N => sum_le_sum fun p _ => by gcongr

theorem X_le_one (h : Adapted ζ e ρ ε) (hε : ε ≤ 1 / 4) (b : ℝ) : nrm (Xb ζ ρ b) ≤ 1 := by
  have a := X_close h b
  have e1 : Xb ζ ρ b = (Xb ζ ρ b - PowerSeries.C ((Real.cos b : ℝ) : ℂ)) + PowerSeries.C ((Real.cos b : ℝ) : ℂ) := by ring
  rw [e1]
  refine (nrm_add _ _).trans ((add_le_add a (nrm_C _).le).trans ?_)
  have e0 := h.eps_nonneg
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
  apply ENNReal.ofReal_le_one.mpr
  have s := Real.sin_sq_add_cos_sq b
  have c1 := Real.abs_cos_le_one b
  have c2 : |Real.cos b| ^ 2 = Real.cos b ^ 2 := sq_abs _
  have s0 := sq_nonneg (Real.sin b)
  nlinarith [abs_nonneg (Real.cos b), mul_le_mul_of_nonneg_right hε s0]

/-- Coefficients of ζ^N: Cauchy estimate with the full radius ρ. -/
theorem zpow_coef (h : Adapted ζ e ρ ε) (hε : ε ≤ 1 / 4) (N : ℕ) (q : ℕ × ℕ) :
    ‖cf (ζ ^ N) q‖ * ρ ^ (q.1 + q.2) ≤ ρ ^ N := by
  have ρ0 := h.rho_pos
  set M := q.1 + q.2 with hM
  have tb : ∀ b : ℝ, ‖coeff M (Tor ρ b (ζ ^ N))‖ ≤ ρ ^ N := fun b => by
    have t : Tor ρ b (ζ ^ N) = X ^ N * (PowerSeries.C ((ρ : ℂ) ^ N) * Xb ζ ρ b ^ N) := by
      have a := Tor_z h b
      unfold Tor at a ⊢
      rw [Phi_pow, a, map_pow]; ring
    rw [t, coeff_X_pow_mul']
    split_ifs with hh
    · rw [PowerSeries.coeff_C_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρ0]
      refine mul_le_of_le_one_right (by positivity) ?_
      have a := (nrm_pow_le _ 1 (X_le_one h hε b) N)
      have a2 : ‖coeff (M - N) (Xb ζ ρ b ^ N)‖ₑ ≤ nrm (Xb ζ ρ b ^ N) := by
        refine le_trans ?_ (ENNReal.le_tsum (f := fun n => W n * ‖coeff n (Xb ζ ρ b ^ N)‖ₑ) (M - N))
        have : 1 ≤ W (M - N) := by
          unfold W; apply ENNReal.one_le_ofReal.mpr; apply Real.one_le_sqrt.mpr
          have : (0 : ℝ) ≤ ((M - N : ℕ) : ℝ) := by positivity
          linarith
        calc _ = 1 * ‖coeff (M - N) (Xb ζ ρ b ^ N)‖ₑ := (one_mul _).symm
          _ ≤ _ := by gcongr
      have a3 := a2.trans a
      rw [one_pow, ← ofReal_norm] at a3
      exact ENNReal.ofReal_le_one.mp a3
    · rw [norm_zero]; positivity
  have key : ∫ b in (-(Real.pi / 2))..(Real.pi / 2), Complex.exp (((-((q.1 : ℤ) - q.2) : ℤ) : ℂ) * Complex.I * b) *
      coeff M (Tor ρ b (ζ ^ N)) = Real.pi * ((ρ : ℂ) ^ M * cf (ζ ^ N) q) := by
    have pt : ∀ b : ℝ, Complex.exp (((-((q.1 : ℤ) - q.2) : ℤ) : ℂ) * Complex.I * b) * coeff M (Tor ρ b (ζ ^ N)) =
        ∑ p ∈ antidiagonal M, (ρ : ℂ) ^ M * cf (ζ ^ N) p *
          Complex.exp ((((p.1 : ℤ) - p.2 - ((q.1 : ℤ) - q.2) : ℤ) : ℂ) * Complex.I * b) := fun b => by
      rw [coeff_Tor, mul_sum, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [mono_exp]
      have : Complex.exp ((((p.1 : ℤ) - p.2 - ((q.1 : ℤ) - q.2) : ℤ) : ℂ) * Complex.I * b) =
          Complex.exp (((-((q.1 : ℤ) - q.2) : ℤ) : ℂ) * Complex.I * b) * Complex.exp ((((p.1 : ℤ) - p.2 : ℤ) : ℂ) * Complex.I * b) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; ring
    simp only [pt]
    rw [intervalIntegral.integral_finsetSum (fun p _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [sum_eq_single q]
    · simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
      rw [intervalIntegral.integral_const]
      rw [show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring, Complex.real_smul]
    · intro p hp hne
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rw [intervalIntegral.integral_const_mul]
      have e2 : ((p.1 : ℤ) - p.2 - ((q.1 : ℤ) - q.2)) = 2 * ((p.1 : ℤ) - q.1) := by omega
      rw [e2, int_exp _ (fun h0 => hne (Prod.ext (by omega) (by omega))), mul_zero]
    · intro h0; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr hM.symm) h0
  have nb := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(Real.pi / 2)) (b := Real.pi / 2) (C := ρ ^ N)
    (f := fun b : ℝ => Complex.exp (((-((q.1 : ℤ) - q.2) : ℤ) : ℂ) * Complex.I * b) * coeff M (Tor ρ b (ζ ^ N)))
    (fun b _ => by
      have : ‖Complex.exp (((-((q.1 : ℤ) - q.2) : ℤ) : ℂ) * Complex.I * b)‖ = 1 := by
        rw [show ((-((q.1 : ℤ) - q.2) : ℤ) : ℂ) * Complex.I * b = (((-((q.1 : ℤ) - q.2) : ℤ) : ℝ) * b : ℝ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, this, one_mul]; exact tb b)
  rw [key, show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring, abs_of_pos Real.pi_pos, norm_mul, norm_mul, norm_pow,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ρ0, abs_of_pos Real.pi_pos] at nb
  have := Real.pi_pos
  have : Real.pi * (‖cf (ζ ^ N) q‖ * ρ ^ M) ≤ Real.pi * ρ ^ N := by linarith
  exact le_of_mul_le_mul_left this Real.pi_pos

theorem geo_sum (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑' p : ℕ × ℕ, ENNReal.ofReal (Real.exp (-δ)) ^ (p.1 + p.2) ≤ ENNReal.ofReal (4 / δ ^ 2) := by
  have e0 := Real.exp_pos (-δ)
  have e1 : Real.exp (-δ) ≤ 1 - δ / 2 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := -δ)
    have h1 : Real.exp (-δ) * (1 + δ) ≤ 1 := by
      have := Real.add_one_le_exp δ
      calc _ ≤ Real.exp (-δ) * Real.exp δ := by gcongr; linarith
        _ = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have g : ∑' j : ℕ, ENNReal.ofReal (Real.exp (-δ)) ^ j ≤ ENNReal.ofReal (2 / δ) := by
    rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ e0.le,
      ← ENNReal.ofReal_inv_of_pos (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    rw [show 2 / δ = (δ / 2)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by positivity) (by linarith)
  rw [ENNReal.tsum_prod (f := fun j k => ENNReal.ofReal (Real.exp (-δ)) ^ (j + k))]
  simp_rw [pow_add, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  refine (mul_le_mul' g g).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp; ring

theorem zpow_nm (h : Adapted ζ e ρ ε) (hε : ε ≤ 1 / 4) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) :
    nm (ρ * Real.exp (-δ)) (ζ ^ N) ≤ ENNReal.ofReal (4 / δ ^ 2) * ENNReal.ofReal ρ ^ N := by
  have ρ0 := h.rho_pos
  refine le_trans ?_ (mul_le_mul' (geo_sum δ hδ hδ1) le_rfl)
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [ENNReal.ofReal_mul ρ0.le, mul_pow, ← mul_assoc, mul_comm]
  gcongr
  rw [← ofReal_norm, ← ENNReal.ofReal_pow ρ0.le, ← ENNReal.ofReal_pow ρ0.le, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (zpow_coef h hε N p)

/-- Composition with ζ costs δ^{-2}, uniformly in the degree. -/
theorem comp_zeta (hζ : Ord 1 ζ) (h : Adapted ζ e ρ ε) (hε : ε ≤ 1 / 4) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (g) :
    nm (ρ * Real.exp (-δ)) (comp g ζ) ≤ ENNReal.ofReal (4 / δ ^ 2) * n1 ρ g := by
  refine (comp_norm hζ _ g).trans ?_
  unfold n1; rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  calc _ ≤ ‖coeff i g‖ₑ * (ENNReal.ofReal (4 / δ ^ 2) * ENNReal.ofReal ρ ^ i) := by gcongr; exact zpow_nm h hε hδ hδ1 i
    _ = _ := by ring

/-- All derivatives of q at m = v(ζ) are controlled by the norm of q∘v. -/
theorem tay_of_adapted (h : Adapted ζ e ρ ε) (hε : ε ≤ 1 / 4) {δ B : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hB : 0 ≤ B)
    (q v : PowerSeries ℂ) (hv : coeff 0 v = 0) (hζ : Ord 1 ζ)
    (hv' : n1 ρ (dd v - 1) ≤ ENNReal.ofReal (1 / 2)) (hq : n1 ρ (q.subst v) ≤ ENNReal.ofReal B) :
    Tay (ρ * Real.exp (-δ) * Real.exp (-δ)) (4 / δ ^ 2 * B) (ρ * δ / 54) q (comp v ζ) := fun k => by
  have ρ0 := h.rho_pos
  have r0 : 0 < ρ * Real.exp (-δ) := by positivity
  have h' := h.mono r0 (mul_le_of_le_one_right ρ0.le (Real.exp_le_one_iff.mpr (by linarith)))
  rw [← comp_subst hζ _ v hv]
  refine (comp_zeta hζ h' hε hδ hδ1 _).trans ?_
  refine (mul_le_mul' le_rfl ((iter_bound ρ0 hδ hδ1 q v hv hv' k).trans (mul_le_mul' le_rfl hq))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_pow, div_pow]; field_simp

end Treschev
