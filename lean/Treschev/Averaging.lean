import Mathlib

/-! The mean values p_n of cos^{2n}. -/
open Real
namespace Treschev

/-- |cos b| ≤ 1 - sin² b / 2. -/
theorem abs_cos_le (b : ℝ) : |cos b| ≤ 1 - sin b ^ 2 / 2 := by
  have h := sin_sq_add_cos_sq b
  have h2 := sq_abs (cos b)
  nlinarith [sq_nonneg (|cos b| - 1)]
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

end Treschev
