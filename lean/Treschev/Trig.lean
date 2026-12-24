import Mathlib

/-! Trigonometric facts: cos(mb)-cos b is divisible by sin² b for odd m, cos(mb)-1 for even m. -/
open Finset Real
namespace Treschev

theorem abs_sin_nat (u : ℕ) (b : ℝ) : |sin (u * b)| ≤ u * |sin b| := by
  induction u with
  | zero => simp
  | succ u ih =>
    push_cast
    rw [add_mul, one_mul, sin_add]
    calc _ ≤ |sin (u * b)| * |cos b| + |cos (u * b)| * |sin b| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |sin (u * b)| * 1 + 1 * |sin b| := by gcongr <;> exact abs_cos_le_one _
      _ ≤ _ := by linarith

theorem abs_sin_int (u : ℤ) (b : ℝ) : |sin (u * b)| ≤ |(u : ℝ)| * |sin b| := by
  obtain ⟨n, rfl | rfl⟩ := u.eq_nat_or_neg
  · simpa using abs_sin_nat n b
  · simpa using abs_sin_nat n b

theorem cos_odd (j k : ℕ) (h : Odd (j + k)) (b : ℝ) :
    |cos (((j : ℝ) - k) * b) - cos b| ≤ (1 + ((j + k : ℕ) : ℝ)) ^ 2 / 2 * sin b ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (j : ℤ) - k = 2 * t + 1 := by
    obtain ⟨s, hs⟩ := h; exact ⟨s - k, by omega⟩
  have hr : (j : ℝ) - k = 2 * t + 1 := by exact_mod_cast ht
  have e : cos (((j : ℝ) - k) * b) - cos b = -2 * sin (((t + 1 : ℤ) : ℝ) * b) * sin ((t : ℤ) * b) := by
    rw [hr, cos_sub_cos]; push_cast; ring_nf
  rw [e, abs_mul, abs_mul]
  have b3 : |((t + 1 : ℤ) : ℝ)| * (2 * |((t : ℤ) : ℝ)|) ≤ (1 + ((j + k : ℕ) : ℝ)) ^ 2 / 2 := by
    have q : |(2 * t + 1 : ℝ)| ≤ ((j + k : ℕ) : ℝ) := by
      have : |2 * t + 1| ≤ ((j + k : ℕ) : ℤ) := by rw [abs_le]; omega
      exact_mod_cast this
    have q2 := sq_le_sq' (by linarith [abs_nonneg (2 * t + 1 : ℝ), abs_le.mp q]) (abs_le.mp q).2
    have q3 : (0 : ℝ) ≤ (t : ℝ) * (t + 1) := by
      have : 0 ≤ t * (t + 1) := by rcases le_or_gt 0 t with h | h <;> nlinarith
      exact_mod_cast this
    have q4 : |((t + 1 : ℤ) : ℝ)| * |((t : ℤ) : ℝ)| = (t : ℝ) * (t + 1) := by
      rw [← abs_mul]; push_cast; rw [mul_comm, abs_of_nonneg q3]
    nlinarith [Nat.cast_nonneg (α := ℝ) (j + k)]
  calc _ ≤ |(-2 : ℝ)| * (|((t + 1 : ℤ) : ℝ)| * |sin b|) * (|((t : ℤ) : ℝ)| * |sin b|) := by
        gcongr <;> exact abs_sin_int _ _
    _ = |((t + 1 : ℤ) : ℝ)| * (2 * |((t : ℤ) : ℝ)|) * sin b ^ 2 := by
        rw [← sq_abs (sin b), abs_neg, abs_two]; ring
    _ ≤ _ := by gcongr

theorem cos_even (j k : ℕ) (h : Even (j + k)) (b : ℝ) :
    |cos (((j : ℝ) - k) * b) - 1| ≤ (1 + ((j + k : ℕ) : ℝ)) ^ 2 / 2 * sin b ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (j : ℤ) - k = 2 * t := by
    obtain ⟨s, hs⟩ := h; exact ⟨s - k, by omega⟩
  have hr : (j : ℝ) - k = 2 * t := by exact_mod_cast ht
  have e : cos (((j : ℝ) - k) * b) - 1 = -2 * sin ((t : ℤ) * b) * sin ((t : ℤ) * b) := by
    rw [hr, mul_assoc, cos_two_mul]; nlinarith [sin_sq_add_cos_sq ((t : ℝ) * b)]
  have b2 : 2 * |((t : ℤ) : ℝ)| ≤ 1 + ((j + k : ℕ) : ℝ) := by
    have : 2 * |t| ≤ 1 + (j + k : ℕ) := by rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
    exact_mod_cast this
  have b0 : 0 ≤ |((t : ℤ) : ℝ)| := abs_nonneg _
  rw [e, abs_mul, abs_mul]
  calc _ ≤ |(-2 : ℝ)| * (|((t : ℤ) : ℝ)| * |sin b|) * (|((t : ℤ) : ℝ)| * |sin b|) := by
        gcongr <;> exact abs_sin_int _ _
    _ = |((t : ℤ) : ℝ)| * (2 * |((t : ℤ) : ℝ)|) * sin b ^ 2 := by
        rw [← sq_abs (sin b), abs_neg, abs_two]; ring
    _ ≤ _ := by gcongr; nlinarith

/-- A symmetric homogeneous form restricted to z=e^{ib}, w=e^{-ib} is a cosine sum. -/
theorem symm_sum (c : ℕ × ℕ → ℂ) (hs : ∀ p, c p.swap = c p) (N : ℕ) (b : ℝ) :
    ∑ p ∈ antidiagonal N, c p * (Complex.exp (b * Complex.I) ^ p.1 * Complex.exp (-(b * Complex.I)) ^ p.2) =
    ∑ p ∈ antidiagonal N, c p * ((cos (((p.1 : ℝ) - p.2) * b) : ℝ) : ℂ) := by
  have key : ∀ j k : ℕ, Complex.exp (b * Complex.I) ^ j * Complex.exp (-(b * Complex.I)) ^ k =
      Complex.exp ((((j : ℝ) - k) * b : ℝ) * Complex.I) := fun j k => by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have sw : ∑ p ∈ antidiagonal N, c p.swap * (Complex.exp (b * Complex.I) ^ p.swap.1 *
        Complex.exp (-(b * Complex.I)) ^ p.swap.2) =
      ∑ p ∈ antidiagonal N, c p * (Complex.exp (b * Complex.I) ^ p.1 * Complex.exp (-(b * Complex.I)) ^ p.2) :=
    sum_bij' (fun p _ => p.swap) (fun p _ => p.swap)
      (fun p h => by rw [HasAntidiagonal.mem_antidiagonal] at h ⊢; simpa [add_comm] using h)
      (fun p h => by rw [HasAntidiagonal.mem_antidiagonal] at h ⊢; simpa [add_comm] using h)
      (fun p _ => Prod.swap_swap p) (fun p _ => Prod.swap_swap p) (fun p _ => rfl)
  have two : ∀ S S' : ℂ, S' = S → S = (S + S') / 2 := fun S S' h => by rw [h]; ring
  rw [two _ _ sw, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [hs p, Prod.fst_swap, Prod.snd_swap, key, key, Complex.ofReal_cos, Complex.cos]
  have : ((((p.2 : ℝ) - p.1) * b : ℝ) : ℂ) * Complex.I = -((((p.1 : ℝ) - p.2) * b : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this]; ring

end Treschev
