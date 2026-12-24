import Treschev.Final
set_option linter.deprecated false

/-! # The first coefficients: f₂ = tan²(θ/2)/2, f₄ = tan⁴(θ/2)/24 -/
open Finset PowerSeries
namespace Treschev

theorem cf_mono (a b : ℕ) (p : ℕ × ℕ) : cf (zz ^ a * ww ^ b) p = if p = (a, b) then 1 else 0 := by
  classical
  rw [cf, zz, ww, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, one_mul, MvPowerSeries.coeff_monomial]
  exact if_congr ⟨fun h => ix_inj h, fun h => congrArg ix h⟩ rfl rfl
theorem dm_lin (μ : ℂ) : dm μ (zz + ww) = K ((μ⁻¹ - μ) / 2) * (zz - ww) := ext_cf fun p => by
  have hx : ∀ p, cf zz p = if p = (1, 0) then 1 else 0 := fun p => by have := cf_mono 1 0 p; rwa [pow_one, pow_zero, mul_one] at this
  have hw : ∀ p, cf ww p = if p = (0, 1) then 1 else 0 := fun p => by have := cf_mono 0 1 p; rwa [pow_one, pow_zero, one_mul] at this
  rw [dm, ll, cf_K_mul, cf_K_mul, cf_sub, cf_rot, cf_rot, cf_add, cf_sub, hx, hw]
  by_cases h1 : p = (1, 0)
  · subst h1; simp; ring
  by_cases h2 : p = (0, 1)
  · subst h2; simp; ring
  simp [h1, h2]
theorem mm_lin {κ μ : ℂ} (hκ : κ * (μ + μ⁻¹) = 1) : mm κ μ (zz + ww) = K (1 / 2) * (zz + ww) := ext_cf fun p => by
  have hx : ∀ p, cf zz p = if p = (1, 0) then 1 else 0 := fun p => by have := cf_mono 1 0 p; rwa [pow_one, pow_zero, mul_one] at this
  have hw : ∀ p, cf ww p = if p = (0, 1) then 1 else 0 := fun p => by have := cf_mono 0 1 p; rwa [pow_one, pow_zero, one_mul] at this
  rw [mm, kk, cf_K_mul, cf_K_mul, cf_add, cf_rot, cf_rot, cf_add, hx, hw]
  by_cases h1 : p = (1, 0)
  · subst h1; simp; linear_combination hκ / 2
  by_cases h2 : p = (0, 1)
  · subst h2; simp; linear_combination hκ / 2
  simp [h1, h2]

/-- the coefficient of z²w in the products that occur -/
theorem M10 : cf (zz + ww) (2, 1) = 0 := by
  rw [show zz + ww = zz ^ 1 * ww ^ 0 + zz ^ 0 * ww ^ 1 by ring, cf_add, cf_mono, cf_mono]; simp
theorem M01 : cf (zz - ww) (2, 1) = 0 := by
  rw [show zz - ww = zz ^ 1 * ww ^ 0 - zz ^ 0 * ww ^ 1 by ring, cf_sub, cf_mono, cf_mono]; simp
theorem M12 : cf ((zz + ww) * (zz - ww) ^ 2) (2, 1) = -1 := by
  rw [show (zz + ww) * (zz - ww) ^ 2 = zz ^ 3 * ww ^ 0 - zz ^ 2 * ww ^ 1 - zz ^ 1 * ww ^ 2 + zz ^ 0 * ww ^ 3 by ring, cf_add, cf_sub, cf_sub,
    cf_mono, cf_mono, cf_mono, cf_mono]; simp
theorem M21 : cf ((zz + ww) ^ 2 * (zz - ww)) (2, 1) = 1 := by
  rw [show (zz + ww) ^ 2 * (zz - ww) = zz ^ 3 * ww ^ 0 + zz ^ 2 * ww ^ 1 - zz ^ 1 * ww ^ 2 - zz ^ 0 * ww ^ 3 by ring, cf_sub, cf_sub, cf_add,
    cf_mono, cf_mono, cf_mono, cf_mono]; simp
theorem M03 : cf ((zz - ww) ^ 3) (2, 1) = -3 := by
  rw [show (zz - ww) ^ 3 = zz ^ 3 * ww ^ 0 - (zz ^ 2 * ww ^ 1 + zz ^ 2 * ww ^ 1 + zz ^ 2 * ww ^ 1) +
      (zz ^ 1 * ww ^ 2 + zz ^ 1 * ww ^ 2 + zz ^ 1 * ww ^ 2) - zz ^ 0 * ww ^ 3 by ring]
  simp only [cf_sub, cf_add, cf_mono]; simp; norm_num

/-- E at z + w with q = 1 + c x² + …: the coefficient of z²w. -/
theorem E_cubic {κ μ c : ℂ} (hκ : κ * (μ + μ⁻¹) = 1) {q : PowerSeries ℂ} (q0 : coeff 0 q = 1) (q1 : coeff 1 q = 0) (q2 : coeff 2 q = c)
    (q3 : coeff 3 q = 0) (q4 : coeff 4 q = 0) :
    cf (EE κ μ q (zz + ww)) (2, 1) = ((μ⁻¹ - μ) / 2) ^ 2 * (c + ((μ⁻¹ - μ) / 2) ^ 2) / 2 := by
  set α := (μ⁻¹ - μ) / 2 with hα
  set x : DS := zz + ww with hx
  set y : DS := zz - ww with hy
  have ox : Ord 1 x := fun p hp => by
    have := cf_lin_pow 1 p; rw [pow_one] at this; rw [this, if_neg (by omega)]
  have oy : Ord 1 y := fun p hp => by
    rw [show p = (0, 0) from Prod.ext (by simp only; omega) (by simp only; omega),
      hy, show zz - ww = zz ^ 1 * ww ^ 0 - zz ^ 0 * ww ^ 1 by ring, cf_sub, cf_mono, cf_mono]; simp
  have c0 : coeff 0 cosc = 1 := by rw [coeff_cosc]; simp
  have c1 : coeff 1 cosc = 0 := by rw [coeff_cosc]; simp
  have c2 : coeff 2 cosc = -1 / 2 := by rw [coeff_cosc]; simp; norm_num
  have c3 : coeff 3 cosc = 0 := by rw [coeff_cosc, show (-Complex.I) ^ 3 = -Complex.I ^ 3 by ring]; simp
  have s0 : coeff 0 sinc = 0 := by rw [coeff_sinc]; simp
  have s1 : coeff 1 sinc = 1 := by rw [coeff_sinc]; simp [← two_mul]
  have s2 : coeff 2 sinc = 0 := by rw [coeff_sinc]; simp
  have s3 : coeff 3 sinc = -1 / 6 := by
    rw [coeff_sinc, show (-Complex.I) ^ 3 = -Complex.I ^ 3 by ring, Complex.I_pow_three]
    have := Complex.I_ne_zero
    simp [Nat.factorial]; field_simp; norm_num
  have Kp : ∀ (a : ℂ) (n : ℕ), K a ^ n = K (a ^ n) := fun a n => by rw [K, K, map_pow]
  have K0 : K (0 : ℂ) = 0 := by simp [K]
  have pr : ∀ (c : PowerSeries ℂ) (G : DS), part 4 c G = K (coeff 0 c) + K (coeff 1 c) * G + K (coeff 2 c) * G ^ 2 + K (coeff 3 c) * G ^ 3 := fun c G => by
    rw [part, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, range_zero, sum_empty]; ring
  have oK : ∀ (a : ℂ) {F : DS}, Ord 1 F → Ord 1 (K a * F) := fun a F h => h.K a
  -- the two products
  have A : cf (comp (dd q) (K (1 / 2) * x) * comp cosc (K α * y)) (2, 1) = c * α ^ 2 / 2 := by
    have o := Ord.congr_mul (comp_part (oK (1 / 2) ox) (dd q) 4) (comp_part (oK α oy) cosc 4)
    have := o (2, 1) (by norm_num)
    rw [cf_sub, sub_eq_zero] at this
    rw [this, pr, pr, coeff_dd, coeff_dd, coeff_dd, coeff_dd]
    simp only [zero_add, Nat.reduceAdd, q1, q2, q3, q4, c0, c1, c2, c3, zero_mul, K0, add_zero, K_one, mul_pow, Kp]
    rw [show K (c * (((1 : ℕ) : ℂ) + 1)) * (K (1 / 2) * x) * (1 + K (-1 / 2) * (K (α ^ 2) * y ^ 2)) =
      K (c * (((1 : ℕ) : ℂ) + 1)) * (K (1 / 2) * x) + K (c * (((1 : ℕ) : ℂ) + 1)) * (K (1 / 2) * (K (-1 / 2) * (K (α ^ 2) * (x * y ^ 2)))) by ring]
    simp only [cf_add, cf_K_mul]; rw [M10, M12]; push_cast; ring
  have B : cf (comp q (K (1 / 2) * x) * comp sinc (K α * y)) (2, 1) = c * α / 4 + α ^ 3 / 2 := by
    have o := Ord.congr_mul (comp_part (oK (1 / 2) ox) q 4) (comp_part (oK α oy) sinc 4)
    have := o (2, 1) (by norm_num)
    rw [cf_sub, sub_eq_zero] at this
    rw [this, pr, pr]
    simp only [q0, q1, q2, q3, s0, s1, s2, s3, zero_mul, K0, add_zero, zero_add, K_one, mul_pow, Kp, one_mul]
    have o5 : cf (x ^ 2 * y ^ 3) (2, 1) = 0 := ((ox.pow 2).mul (oy.pow 3)) (2, 1) (by norm_num)
    rw [show (1 + K c * (K ((1 / 2) ^ 2) * x ^ 2)) * (K α * y + K (-1 / 6) * (K (α ^ 3) * y ^ 3)) =
      K α * y + K (-1 / 6) * (K (α ^ 3) * y ^ 3) + K c * (K ((1 / 2) ^ 2) * (K α * (x ^ 2 * y))) +
        K c * (K ((1 / 2) ^ 2) * (K (-1 / 6) * (K (α ^ 3) * (x ^ 2 * y ^ 3)))) by ring]
    simp only [cf_add, cf_K_mul]; rw [M01, M03, M21, o5]; ring
  have m : mm κ μ x = K (1 / 2) * x := mm_lin hκ
  have d : dm μ x = K α * y := dm_lin μ
  rw [EE, cf_add, cf_rot, cf_rot, Ya, Yb, cf_sub, cf_add, QQ, QQ, CC, SS, m, d, kk, ll, mul_assoc, mul_assoc, cf_K_mul, cf_K_mul, A, B]
  norm_num
  rw [show μ⁻¹ = μ + 2 * α by rw [hα]; ring] at hκ ⊢
  linear_combination (c * α ^ 2 / 4) * hκ

/-- The coefficients in the normalisation of the proof. -/
theorem q_coeff {κ μ : ℂ} (μ0 : μ ≠ 0) (hκ : κ * (μ + μ⁻¹) = 1) {q : PowerSeries ℂ} {φ : DS} (s : Sol κ μ q φ) (o : OddS φ) :
    coeff 2 q = 2 - (μ + μ⁻¹) ^ 2 / 2 ∧
    3 / 4 * coeff 4 q = -(((μ⁻¹ - μ) / 2) ^ 2 * (coeff 2 q + ((μ⁻¹ - μ) / 2) ^ 2) / 2) := by
  have hi : μ * μ⁻¹ = 1 := mul_inv_cancel₀ μ0
  have q1 : coeff 1 q = 0 := s.even 1 (by decide)
  have m1 : mlt κ (μ * μ) q 1 = 0 := by
    have := E_deg1 μ0 hκ q1 s.nrm (p := (1, 0)) rfl
    rw [s.eq, s.nrm.a] at this
    simpa [cf] using this.symm
  have h2 : coeff 2 q = 2 - (μ + μ⁻¹) ^ 2 / 2 := by
    have m := m1
    rw [mlt, Aq, s.q0, zpow_one, zpow_one, mul_inv] at m
    have e : κ ^ 2 / 2 * coeff 2 q * (μ + μ⁻¹) ^ 2 = 1 - (μ + μ⁻¹) ^ 2 / 4 := by
      linear_combination m + (κ ^ 2 * coeff 2 q + 1 / 2) * hi
    have e2 : κ ^ 2 * (μ + μ⁻¹) ^ 2 = 1 := by rw [← mul_pow, hκ, one_pow]
    linear_combination 2 * e - coeff 2 q * e2
  refine ⟨h2, ?_⟩
  set q' : PowerSeries ℂ := 1 + PowerSeries.C (coeff 2 q) * X ^ 2 with hq'
  have cq : ∀ i, coeff i q' = (if i = 0 then 1 else 0) + coeff 2 q * (if i = 2 then 1 else 0) := fun i => by
    rw [hq', map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  set L : DS := zz + ww with hL
  have oL : Ord 1 L := fun p hp => by
    have := cf_lin_pow 1 p; rw [pow_one] at this; rw [this, if_neg (by omega)]
  have o3 : Ord 3 (φ - L) := fun p hp => by
    by_cases h : p.1 + p.2 < 2
    · exact s.nrm.sub_lin p h
    · have h2 : p.1 + p.2 = 2 := by omega
      have := cf_lin_pow 1 p; rw [pow_one] at this
      rw [cf_sub, o p (h2 ▸ by decide), this, if_neg (by omega), sub_zero]
  have l := lead_all (κ := κ) (q := q') (φ := L) (u := φ - L) (dq := q - q') μ0 hκ (n := 3) (by norm_num) oL
    (by rw [add_sub_cancel]; exact s.nrm) o3 (fun i hi => by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rw [map_sub, cq]
      rcases this with rfl | rfl | rfl | rfl
      · rw [s.q0]; simp
      · rw [q1]; simp
      · simp
      · rw [s.even 3 (by decide)]; simp) (p := (2, 1)) rfl
  have m1' : mlt κ (μ * μ) q' 1 = 0 := by
    rw [← m1, mlt, mlt, Aq, Aq, cq, cq, s.q0]; simp
  rw [add_sub_cancel, add_sub_cancel, s.eq, E_cubic (c := coeff 2 q) hκ (by rw [cq]; simp) (by rw [cq]; simp) (by rw [cq]; simp) (by rw [cq]; simp)
    (by rw [cq]; simp), map_sub, cq, show (((2, 1) : ℕ × ℕ).1 : ℤ) - (((2, 1) : ℕ × ℕ).2 : ℤ) = 1 by norm_num, m1', zpow_one, zpow_one,
    show Nat.choose 3 ((2, 1) : ℕ × ℕ).1 = 3 by decide] at l
  norm_num [cf] at l
  linear_combination -l - 3 / 4 * coeff 4 q * hκ

/-- **The coefficients f₂ and f₄** (Lemma 5.4 of the paper). For λ = e^{iθ} with cos(θ/2) ≠ 0 and every formal solution with φ odd, f₂ = tan²(θ/2)/2 and
f₄ = tan⁴(θ/2)/24. The solution in `treschev` is of this kind. -/
theorem f_coeff {θ : ℝ} (hθ : Real.cos (θ / 2) ≠ 0) {f : PowerSeries ℂ} {φ : DS} (h : Formal (Complex.exp (θ * Complex.I)) f φ)
    (o : OddS φ) : coeff 2 f = ((Real.tan (θ / 2) ^ 2 / 2 : ℝ) : ℂ) ∧ coeff 4 f = ((Real.tan (θ / 2) ^ 4 / 24 : ℝ) : ℂ) := by
  have hl : Complex.exp (θ * Complex.I) = mu θ * mu θ := by rw [mu, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hl] at h
  have μ0 : mu θ ≠ 0 := Complex.exp_ne_zero _
  set C : ℂ := ((Real.cos (θ / 2) : ℝ) : ℂ) with hC
  set S : ℂ := ((Real.sin (θ / 2) : ℝ) : ℂ) with hS
  have c0 : C ≠ 0 := by rw [hC]; exact_mod_cast hθ
  have two : mu θ + (mu θ)⁻¹ = 2 * C := by
    rw [mu, ← Complex.exp_neg, hC, Complex.ofReal_cos, Complex.two_cos, neg_mul]
  have dif : ((mu θ)⁻¹ - mu θ) / 2 = -(S * Complex.I) := by
    rw [mu, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, hS, Complex.ofReal_sin]; ring
  have sc : S ^ 2 + C ^ 2 = 1 := by rw [hS, hC]; exact_mod_cast Real.sin_sq_add_cos_sq (θ / 2)
  have hκ : ka θ * (mu θ + (mu θ)⁻¹) = 1 := by rw [two, ka, ← hC]; field_simp
  have κ0 : ka θ ≠ 0 := fun h => by rw [h, zero_mul] at hκ; exact zero_ne_one hκ
  have o1 : Ord 1 φ := fun p hp => by
    rw [show p = (0, 0) from Prod.ext (by simp only; omega) (by simp only; omega)]; exact h.z0
  have s : Sol (ka θ) (mu θ) (PowerSeries.rescale (ka θ)⁻¹ f) φ :=
    ⟨fun i hi => by rw [PowerSeries.coeff_rescale, h.even i hi, mul_zero], by rw [PowerSeries.coeff_rescale, h.f0, pow_zero, one_mul],
      ⟨o1, h.z1, h.z2⟩, by rw [EL_eq κ0 μ0 _ o1]; exact h.eq⟩
  obtain ⟨a, b⟩ := q_coeff μ0 hκ s o
  have ik : (ka θ)⁻¹ = 2 * C := by rw [ka, one_div, inv_inv]
  have ts : ((Real.tan (θ / 2) : ℝ) : ℂ) = S / C := by rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  have I2 := Complex.I_sq
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, dif, ik] at b
  rw [PowerSeries.coeff_rescale, two, ik] at a
  have a' : C ^ 2 * coeff 2 f = S ^ 2 / 2 := by linear_combination a / 4 - sc / 2
  rw [show ((Real.tan (θ / 2) ^ 2 / 2 : ℝ) : ℂ) = (S / C) ^ 2 / 2 by rw [← ts]; push_cast; ring,
    show ((Real.tan (θ / 2) ^ 4 / 24 : ℝ) : ℂ) = (S / C) ^ 4 / 24 by rw [← ts]; push_cast; ring]
  constructor
  · field_simp; linear_combination 2 * a'
  · have b' : C ^ 4 * coeff 4 f = S ^ 4 / 24 := by
      have e : (-(S * Complex.I)) ^ 2 = -S ^ 2 := by linear_combination S ^ 2 * I2
      rw [e] at b
      linear_combination b / 12 + S ^ 2 / 6 * a'
    field_simp; linear_combination 24 * b'
end Treschev
