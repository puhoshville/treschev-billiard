import Treschev.Averaging
set_option linter.deprecated false

/-! Averages over the half circle. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-- Averaging a monomial over the half circle. -/
theorem int_exp (t : ℤ) (ht : t ≠ 0) :
    ∫ b in (-(Real.pi / 2))..(Real.pi / 2), Complex.exp (((2 * t : ℤ) : ℂ) * Complex.I * b) = 0 := by
  have hc : ((2 * t : ℤ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (by omega : (2 * t : ℤ) ≠ 0)) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc]
  have : ((2 * t : ℤ) : ℂ) * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
      ((2 * t : ℤ) : ℂ) * Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) + t * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]; simp
theorem mono_exp (p : ℕ × ℕ) (b : ℝ) :
    Complex.exp (b * Complex.I) ^ p.1 * Complex.exp (-(b * Complex.I)) ^ p.2 =
      Complex.exp ((((p.1 : ℤ) - p.2 : ℤ) : ℂ) * Complex.I * b) := by
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1; push_cast; ring
theorem integral_cos (n : ℕ) :
    ∫ b in (-(Real.pi / 2))..(Real.pi / 2), Real.cos b ^ (2 * n) = Real.pi * p n := by
  have h1 : ∫ b in (-(Real.pi / 2))..(Real.pi / 2), Real.cos b ^ (2 * n) = ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (2 * n) := by
    have := intervalIntegral.integral_comp_add_right (a := -(Real.pi / 2)) (b := Real.pi / 2)
      (fun x => Real.sin x ^ (2 * n)) (Real.pi / 2)
    simp only [Real.sin_add_pi_div_two] at this
    rw [this]; congr 1 <;> ring
  rw [h1, integral_sin_pow_even]
  clear h1
  congr 1
  induction n with
  | zero => simp [p]
  | succ n ih =>
    rw [prod_range_succ, ih]
    have := p_succ n
    field_simp
    linarith

end Treschev
