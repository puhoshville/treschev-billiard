import Mathlib
set_option linter.deprecated false

/-! Inversion of a lower-triangular operator that is diagonal + (relatively) small in ℓ¹. -/
open Finset
namespace Treschev

noncomputable def solve (M : ℕ → ℕ → ℂ) (g : ℕ → ℂ) (j : ℕ) : ℂ :=
  (g j - ∑ n : Fin j, M j n * solve M g n) / M j j
termination_by j
decreasing_by exact n.2

theorem solve_spec (M : ℕ → ℕ → ℂ) (hd : ∀ j, M j j ≠ 0) (g : ℕ → ℂ) (j : ℕ) :
    ∑ n ∈ range (j + 1), M j n * solve M g n = g j := by
  rw [sum_range_succ]
  conv_lhs => enter [2]; rw [solve]
  rw [mul_div_cancel₀ _ (hd j), ← Fin.sum_univ_eq_sum_range (fun n => M j n * solve M g n)]
  ring

theorem solve_unique (M : ℕ → ℕ → ℂ) (hd : ∀ j, M j j ≠ 0) (f f' : ℕ → ℂ)
    (h : ∀ j, ∑ n ∈ range (j + 1), M j n * f n = ∑ n ∈ range (j + 1), M j n * f' n) : f = f' := by
  funext j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have := h j
    rw [sum_range_succ, sum_range_succ,
      sum_congr rfl (fun n hn => by rw [ih n (mem_range.mp hn)])] at this
    exact mul_left_cancel₀ (hd j) (add_left_cancel this)

/-- If each column of (M - diag p)/p has ℓ¹ norm (radius ρ) at most 1/2, the inverse is bounded. -/
theorem triangular_bound (M : ℕ → ℕ → ℂ) (p : ℕ → ℝ) (hp : ∀ n, 0 < p n) (ρ : ℝ) (hρ : 0 < ρ)
    (hcol : ∀ n K, ∑ k ∈ range K, ‖(ρ : ℂ) ^ (2 * k) * M (n + k) n - (if k = 0 then (p n : ℂ) else 0)‖ / p (n + k)
      ≤ 1 / 2)
    (f g : ℕ → ℂ) (h : ∀ j, ∑ n ∈ range (j + 1), M j n * f n = g j) (J : ℕ) :
    ∑ j ∈ range J, ‖f j‖ * ρ ^ (2 * j) ≤ 2 * ∑ j ∈ range J, ‖g j‖ * ρ ^ (2 * j) / p j := by
  let a : ℕ → ℕ → ℝ := fun j n =>
    ‖(ρ : ℂ) ^ (2 * (j - n)) * M j n - (if j - n = 0 then (p n : ℂ) else 0)‖ / p j
  have step : ∀ j, ‖f j‖ * ρ ^ (2 * j) ≤ ‖g j‖ * ρ ^ (2 * j) / p j +
      ∑ n ∈ range (j + 1), a j n * (‖f n‖ * ρ ^ (2 * n)) := fun j => by
    have e : (p j : ℂ) * (f j * (ρ : ℂ) ^ (2 * j)) = g j * (ρ : ℂ) ^ (2 * j) -
        ∑ n ∈ range (j + 1), ((ρ : ℂ) ^ (2 * (j - n)) * M j n - (if j - n = 0 then (p n : ℂ) else 0)) *
          (f n * (ρ : ℂ) ^ (2 * n)) := by
      have e1 : ∀ n ∈ range (j + 1), ((ρ : ℂ) ^ (2 * (j - n)) * M j n - (if j - n = 0 then (p n : ℂ) else 0)) *
          (f n * (ρ : ℂ) ^ (2 * n)) = (M j n * f n) * (ρ : ℂ) ^ (2 * j) -
            (if n = j then (p j : ℂ) * (f j * (ρ : ℂ) ^ (2 * j)) else 0) := fun n hn => by
        have hn' : n ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hn)
        have pw : (ρ : ℂ) ^ (2 * j) = (ρ : ℂ) ^ (2 * (j - n)) * (ρ : ℂ) ^ (2 * n) := by
          rw [← pow_add]; congr 1; omega
        by_cases hh : n = j
        · subst hh; simp; ring
        · rw [if_neg (by omega), if_neg hh, pw]; ring
      rw [sum_congr rfl e1, sum_sub_distrib, ← sum_mul, h j, sum_ite_eq' (range (j + 1)) j, if_pos (by simp)]
      ring
    have n1 : p j * (‖f j‖ * ρ ^ (2 * j)) = ‖(p j : ℂ) * (f j * (ρ : ℂ) ^ (2 * j))‖ := by
      simp [abs_of_pos (hp j), abs_of_pos hρ]
    have n2 : p j * (‖f j‖ * ρ ^ (2 * j)) ≤ ‖g j‖ * ρ ^ (2 * j) +
        ∑ n ∈ range (j + 1), (p j * a j n) * (‖f n‖ * ρ ^ (2 * n)) := by
      rw [n1, e]
      refine (norm_sub_le _ _).trans (add_le_add (by simp [abs_of_pos hρ]) ((norm_sum_le _ _).trans ?_))
      refine sum_le_sum fun n _ => le_of_eq ?_
      rw [norm_mul, mul_div_cancel₀ _ (hp j).ne']; simp [abs_of_pos hρ]
    have : p j * (‖f j‖ * ρ ^ (2 * j)) ≤ p j * (‖g j‖ * ρ ^ (2 * j) / p j +
      ∑ n ∈ range (j + 1), a j n * (‖f n‖ * ρ ^ (2 * n))) := by
      rw [mul_add, mul_div_cancel₀ _ (hp j).ne', mul_sum]
      simpa only [mul_assoc] using n2
    exact le_of_mul_le_mul_left this (hp j)
  have swap : ∑ j ∈ range J, ∑ n ∈ range (j + 1), a j n * (‖f n‖ * ρ ^ (2 * n)) ≤
      ∑ n ∈ range J, 1 / 2 * (‖f n‖ * ρ ^ (2 * n)) := by
    rw [sum_comm' (t' := range J) (s' := fun n => Ico n J) (fun x y => by simp only [mem_range, mem_Ico]; omega)]
    refine sum_le_sum fun n _ => ?_
    rw [← sum_mul, sum_Ico_eq_sum_range]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := hcol n (J - n)
    simpa only [a, Nat.add_sub_cancel_left] using this
  have total := (sum_le_sum fun j (_ : j ∈ range J) => step j)
  rw [sum_add_distrib] at total
  rw [← mul_sum] at swap
  linarith

end Treschev
