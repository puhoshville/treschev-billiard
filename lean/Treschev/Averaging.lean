import Mathlib

/-! Elementary estimates of Lemma 1 (averaging operator in the adapted basis). -/
open Real

namespace Treschev

/-- |cos b| ≤ 1 - sin² b / 2. -/
theorem abs_cos_le (b : ℝ) : |cos b| ≤ 1 - sin b ^ 2 / 2 := by
  have h := sin_sq_add_cos_sq b
  have h2 := sq_abs (cos b)
  nlinarith [sq_nonneg (|cos b| - 1)]

/-- Estimate (1): on the torus the adapted coordinate stays in the disc, with a quadratic gain. -/
theorem norm_x_le (b ρ : ℝ) (κ : ℂ) (hρ : 0 ≤ ρ) (h : ρ * ‖κ‖ ≤ 1 / 4) :
    ‖((cos b : ℝ) : ℂ) + ((ρ * sin b ^ 2 : ℝ) : ℂ) * κ‖ ≤ 1 - sin b ^ 2 / 4 := by
  have h1 : ‖((cos b : ℝ) : ℂ)‖ = |cos b| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖((ρ * sin b ^ 2 : ℝ) : ℂ) * κ‖ = ρ * sin b ^ 2 * ‖κ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h3 := norm_add_le ((cos b : ℝ) : ℂ) (((ρ * sin b ^ 2 : ℝ) : ℂ) * κ)
  rw [h1, h2] at h3
  have h4 := abs_cos_le b
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (sin b))]

/-- Diagonal entries of the averaging operator. -/
noncomputable def p (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / 4 ^ n

theorem p_pos (n : ℕ) : 0 < p n := by
  have : (0 : ℝ) < Nat.centralBinom n := by exact_mod_cast Nat.centralBinom_pos n
  unfold p; positivity

theorem p_succ (n : ℕ) : (2 * (n : ℝ) + 2) * p (n + 1) = (2 * n + 1) * p n := by
  have h : ((n : ℝ) + 1) * Nat.centralBinom (n + 1) = 2 * (2 * n + 1) * Nat.centralBinom n := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold p
  rw [pow_succ]
  field_simp
  linarith

theorem p_sq_mono_step (n : ℕ) :
    p n ^ 2 * (4 * n + 1) ≤ p (n + 1) ^ 2 * (4 * ((n : ℝ) + 1) + 1) := by
  have h := p_succ n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : p (n + 1) = (2 * n + 1) / (2 * n + 2) * p n := by
    field_simp; linarith
  rw [e, mul_pow, div_pow]
  have key : (4 * (n : ℝ) + 1) ≤ (2 * n + 1) ^ 2 / (2 * n + 2) ^ 2 * (4 * (n + 1) + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key (sq_nonneg (p n))]

/-- Dividing by the diagonal costs only √(1+4k): p_n / p_{n+k} ≤ √(1+4k), uniformly in n. -/
theorem p_ratio (n k : ℕ) : p n ≤ √(1 + 4 * k) * p (n + k) := by
  have mono : p n ^ 2 * (4 * n + 1) ≤ p (n + k) ^ 2 * (4 * ((n + k : ℕ) : ℝ) + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans ?_
      have := p_sq_mono_step (n + k)
      rw [← add_assoc]; push_cast at this ⊢; exact this
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hq := p_pos (n + k)
  have hs : √(1 + 4 * (k : ℝ)) ^ 2 = 1 + 4 * k := Real.sq_sqrt (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, hs]
  push_cast at mono
  have : p (n + k) ^ 2 * (4 * ((n : ℝ) + k) + 1) ≤ p (n + k) ^ 2 * ((1 + 4 * k) * (4 * n + 1)) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _); nlinarith [mul_nonneg hn hk]
  have h5 : p n ^ 2 * (4 * n + 1) ≤ ((1 + 4 * k) * p (n + k) ^ 2) * (4 * n + 1) := by
    calc _ ≤ _ := mono
      _ ≤ _ := this
      _ = _ := by ring
  exact le_of_mul_le_mul_right h5 (by positivity)

theorem summable_weight : Summable fun k : ℕ => √(1 + 4 * (k : ℝ)) / (1 + k) ^ 2 := by
  have base : Summable fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by norm_num))
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (base.mul_left 2)
  have hk : (0 : ℝ) < 1 + k := by positivity
  have h1 : √(1 + 4 * (k : ℝ)) ≤ 2 * √(1 + k) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hk.le]; linarith
  have h2 : (1 + (k : ℝ)) ^ (3 / 2 : ℝ) * √(1 + k) = (1 + k) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hk, ← Real.rpow_natCast]; norm_num
  have h3 : 0 < (1 + (k : ℝ)) ^ (3 / 2 : ℝ) := by positivity
  have h4 : 0 < √(1 + (k : ℝ)) := by positivity
  push_cast
  rw [add_comm (k : ℝ) 1, ← h2, mul_one_div, div_le_div_iff₀ (by positivity) h3]
  nlinarith [mul_le_mul_of_nonneg_right h1 h3.le]

/-- Step 4: the column bound is uniform in n. -/
theorem column_bound (n : ℕ) (g : ℕ → ℂ) (B : ℝ) (_hB : 0 ≤ B)
    (hg : ∀ k, ‖g k‖ ≤ B * p n / (1 + k) ^ 2) :
    Summable (fun k => ‖g k‖ / p (n + k)) ∧
    ∑' k, ‖g k‖ / p (n + k) ≤ B * ∑' k : ℕ, √(1 + 4 * (k : ℝ)) / (1 + k) ^ 2 := by
  have le : ∀ k, ‖g k‖ / p (n + k) ≤ B * (√(1 + 4 * (k : ℝ)) / (1 + k) ^ 2) := fun k => by
    rw [div_le_iff₀ (p_pos _)]
    refine (hg k).trans ?_
    have := mul_le_mul_of_nonneg_left (p_ratio n k) _hB
    calc B * p n / (1 + (k : ℝ)) ^ 2 ≤ B * (√(1 + 4 * k) * p (n + k)) / (1 + k) ^ 2 := by gcongr
      _ = _ := by ring
  have s := summable_weight.mul_left B
  have s' := Summable.of_nonneg_of_le (fun k => div_nonneg (norm_nonneg _) (p_pos _).le) le s
  exact ⟨s', (s'.tsum_le_tsum le s).trans_eq tsum_mul_left⟩

end Treschev
