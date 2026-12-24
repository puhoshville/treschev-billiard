import Treschev.N.Action
import Treschev.N.Billiard
/-! # n dimensions: the table step for the billiard generating function (algebra only, no estimates) -/
open Finset MvPowerSeries
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {lam : ι → ℂ} (hl : ∀ i, lam i ≠ 0) (φ : ι → Ser (ι ⊕ ι))

/-- the average of S(φ,φ⁺) as a function of F -/
theorem average_SF (h0 : ∀ i, constantCoeff (φ i) = 0) (F : Ser ι) (t : ι →₀ ℕ) :
    coeff (jk (t, t)) (subst (el φ (pl hl φ)) (SF F)) = coeff (jk (t, t)) (GG φ (pl hl φ) * subst (mm φ (pl hl φ)) F) :=
  congrArg _ (SF_apply F h0 (pl0 hl φ h0))

/-- **Identities (7).** If ΔF solves the averaged equation ⟨G ΔF(m)⟩ = -⟨S⟩ off t = 0, then the error for F + ΔF
is exactly orthogonal on average to every Euler field x_a ∂_a φ. -/
theorem table_exact (h0 : ∀ i, constantCoeff (φ i) = 0) (F ΔF : Ser ι)
    (h : ∀ t : ι →₀ ℕ, t ≠ 0 → coeff (jk (t, t)) (GG φ (pl hl φ) * subst (mm φ (pl hl φ)) ΔF) = -coeff (jk (t, t)) (subst (el φ (pl hl φ)) (SF F)))
    (a : ι ⊕ ι) (t : ι →₀ ℕ) : coeff (jk (t, t)) (∑ i, Err hl (SF (F + ΔF)) φ i * EF a (φ i)) = 0 := by
  rw [noether hl _ φ h0]
  by_cases ht : t = 0
  · subst ht; rcases a with a | a <;> simp [jk]
  · rw [SF_add, subst_add (hs_el h0 (pl0 hl φ h0)), map_add, average_SF hl φ h0 ΔF, h t ht, add_neg_cancel, mul_zero]
end Treschev.N
#print axioms Treschev.N.table_exact
