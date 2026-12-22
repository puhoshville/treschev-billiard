import Mathlib

/-! Exact algebra of the Newton step, in a field with an automorphism σ (rotation by λ). -/
namespace Treschev
variable {R : Type*} [Field R] (σ : R ≃+* R)

/-- L u = h⁻ u⁻ + B u + h u⁺, the linearisation of E in φ; h = ∂₁₂S(φ,φ⁺). -/
def L (h B u : R) : R := σ.symm h * σ.symm u + B * u + h * σ u

/-- Levi–Moser factorisation. -/
theorem levi_moser (h B η v : R) :
    η * L σ h B (η * v) - v * (η * L σ h B η) =
      h * η * σ η * (σ v - v) - σ.symm (h * η * σ η * (σ v - v)) := by
  simp only [L, map_mul, map_sub, RingEquiv.symm_apply_apply]; ring

/-- Wronskian: W - W⁻ = η Lβ - β Lη. -/
theorem wronskian (h B η β : R) :
    h * (η * σ β - β * σ η) - σ.symm (h * (η * σ β - β * σ η)) =
      η * L σ h B β - β * L σ h B η := by
  simp only [L, map_mul, map_sub, RingEquiv.symm_apply_apply]; ring

variable {A : Type*} [AddCommGroup A] (avg : R →+ A) (hσ : ∀ f, avg (σ f) = avg f)
include hσ

/-- The second solvability condition reduces to ⟨Fβ⟩ (in the text it is zero exactly). -/
theorem obstruction (g F η β : R) (hη : η ≠ 0) (hg : g - σ.symm g = -(η * F)) :
    avg (g * (σ (β / η) - β / η)) = avg (F * β) := by
  have h1 : avg (g * σ (β / η)) = avg (σ.symm g * (β / η)) := by
    rw [← hσ (σ.symm g * (β / η))]; simp
  have h2 : (g - σ.symm g) * (β / η) = -(F * β) := by rw [hg]; field_simp
  calc avg (g * (σ (β / η) - β / η)) = avg (g * σ (β / η)) - avg (g * (β / η)) := by
        rw [mul_sub, map_sub]
    _ = -avg ((g - σ.symm g) * (β / η)) := by rw [h1, sub_mul, map_sub]; abel
    _ = avg (F * β) := by rw [h2, map_neg, neg_neg]

/-- ⟨E·Dφ⟩ = ⟨D S⟩, for D = z∂_z or w∂_w. Here S1, S2 are ∂₁S, ∂₂S at (φ,φ⁺), Dφ = η. -/
theorem average_identity (S1 S2 η : R) :
    avg ((σ.symm S2 + S1) * η) = avg (S1 * η + S2 * σ η) := by
  have : avg (σ.symm S2 * η) = avg (S2 * σ η) := by rw [← hσ (σ.symm S2 * η)]; simp
  rw [add_mul, map_add, map_add, this, add_comm]
omit hσ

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

end Treschev
