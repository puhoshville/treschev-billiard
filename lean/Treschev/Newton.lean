import Mathlib

/-! Quadratic convergence with geometric loss of constants. -/
open Finset
namespace Treschev

/-- Quadratic convergence with geometric loss of constants. -/
theorem newton_iteration (ε : ℕ → ℝ) (K a : ℝ) (hK : 0 < K) (ha : 1 ≤ a) (h0 : ∀ n, 0 ≤ ε n)
    (h : ∀ n, ε (n + 1) ≤ K * a ^ n * ε n ^ 2) (n : ℕ) :
    K * a ^ (n + 1) * ε n ≤ (K * a * ε 0) ^ (2 ^ n) := by
  have ha0 : 0 < a := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hy : 0 ≤ K * a ^ (n + 1) * ε n := mul_nonneg (by positivity) (h0 n)
    calc K * a ^ (n + 1 + 1) * ε (n + 1) ≤ K * a ^ (n + 1 + 1) * (K * a ^ n * ε n ^ 2) := by
          gcongr; exact h n
      _ = (K * a ^ (n + 1) * ε n) ^ 2 := by ring
      _ ≤ ((K * a * ε 0) ^ (2 ^ n)) ^ 2 := by gcongr
      _ = _ := by rw [← pow_mul, pow_succ]

theorem sum_double_exp (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) (n : ℕ) : ∑ k ∈ range n, y ^ (2 ^ k) ≤ 2 * y := by
  have : ∀ n : ℕ, ∑ k ∈ range n, y ^ (2 ^ k) ≤ 2 * y - 2 * y * (1 / 2) ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have a : y ^ (2 ^ n) ≤ y ^ (n + 1) := pow_le_pow_of_le_one h0 (by linarith) (Nat.lt_two_pow_self)
      have b : y ^ (n + 1) ≤ y * (1 / 2) ^ n := by
        rw [pow_succ, mul_comm]; gcongr
      rw [pow_succ (1 / 2 : ℝ)]; linarith
  have h := this n
  have : 0 ≤ 2 * y * (1 / 2) ^ n := by positivity
  linarith

end Treschev
