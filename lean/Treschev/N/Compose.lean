import Treschev.N.Taylor
import Treschev.N.LemmaTwo
import Treschev.N.LemmaOne
/-! # n dimensions: composition with the adapted coordinate ζ

Lemma 2 fed into the Taylor formula. Q is measured on the ball of radius ρ₁, ζ on the ball of radius ρ < ρ₁,
the results on the ball of radius ρθ. The perturbation η of the argument has size x·y with ρ + n y ≤ ρ₁, x ≤ 1/2. -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ζ : ι → Ser (ι ⊕ ι)} {e : Ser (ι ⊕ ι)}

theorem Adapted.const (h : Adapted ζ e) (l : ι) : constantCoeff (ζ l) = 0 := by
  have := h.z_par l 0 (fun κ hκ => by have := DFunLike.congr_fun hκ l; simp at this) (0, 0) (by simp)
  rwa [jk_zero, coeff_zero_eq_constantCoeff_apply] at this
theorem Adapted.hasSubst (h : Adapted ζ e) : HasSubst ζ := hasSubst_of_constantCoeff_zero h.const

/-- the loss constant (1-θ)^{-2n}, of order δ^{-2n} for θ = e^{-δ} -/
noncomputable def loss (ι : Type*) [Fintype ι] (θ : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1 - θ)⁻¹ ^ (2 * Fintype.card ι))

/-- ‖Q(ζ)‖ at radius ρθ from ‖Q‖ at radius ρ -/
theorem comp_zeta [Nonempty ι] (h : Adapted ζ e) {ρ θ : ℝ} (hρ : 0 < ρ) (hs : small ζ e ρ ≤ 1) (t0 : 0 ≤ θ) (t1 : θ < 1) (Q : Ser ι) :
    nc (Wb (ρ * θ)) (subst ζ Q) ≤ loss ι θ * nc (Wn ρ) Q := by
  rw [← sb_apply h.hasSubst]
  exact (Loc.sb h.hasSubst).norm (fun N => by rw [sb_mono]; exact lemma_two h hρ hs t0 t1 N) Q

/-- ‖(∂_l Q)(ζ)‖ -/
theorem comp_zeta_D [Nonempty ι] (h : Adapted ζ e) {ρ ρ₁ θ y : ℝ} (hρ : 0 < ρ) (hs : small ζ e ρ ≤ 1) (t0 : 0 ≤ θ) (t1 : θ < 1)
    (hy : 0 < y) (hr : ρ + Fintype.card ι * y ≤ ρ₁) (l : ι) (Q : Ser ι) :
    nc (Wb (ρ * θ)) (subst ζ (D l Q)) ≤ loss ι θ * (ENNReal.ofReal y⁻¹ * nc (Wn ρ₁) Q) :=
  (comp_zeta h hρ hs t0 t1 _).trans (mul_le_mul' le_rfl (D_one hρ.le (hρ.trans_le (le_trans (le_add_of_nonneg_right (by positivity)) hr)) hy hr l Q))

section
variable [Nonempty ι] (h : Adapted ζ e) {ρ ρ₁ θ y x : ℝ} (hρ : 0 < ρ) (hs : small ζ e ρ ≤ 1) (t0 : 0 ≤ θ) (t1 : θ < 1)
  (hy : 0 ≤ y) (hr : ρ + Fintype.card ι * y ≤ ρ₁) (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2) {η : ι → Ser (ι ⊕ ι)}
  (h0 : ∀ i, constantCoeff (η i) = 0) (hη : ∀ i, nc (Wb (ρ * θ)) (η i) ≤ ENNReal.ofReal (x * y)) (Q : Ser ι)
include h hρ hs t0 t1 hy hr x0 x1 h0 hη

theorem zeta_taylor_zero : nc (Wb (ρ * θ)) (subst (ζ + η) Q) ≤ loss ι θ * ENNReal.ofReal (2 ^ Fintype.card ι) * nc (Wn ρ₁) Q :=
  taylor_zero (isW_ball (by positivity)) hρ.le (hρ.trans_le (le_trans (le_add_of_nonneg_right (by positivity)) hr)) hy hr x0 x1
    (lemma_two h hρ hs t0 t1) hη (h.hasSubst.add (hasSubst_of_constantCoeff_zero h0)) Q
theorem zeta_taylor_one : nc (Wb (ρ * θ)) (subst (ζ + η) Q - subst ζ Q) ≤
    loss ι θ * ENNReal.ofReal (2 ^ Fintype.card ι * (2 * x)) * nc (Wn ρ₁) Q :=
  taylor_one (isW_ball (by positivity)) hρ.le (hρ.trans_le (le_trans (le_add_of_nonneg_right (by positivity)) hr)) hy hr x0 x1
    (lemma_two h hρ hs t0 t1) hη h.hasSubst (h.hasSubst.add (hasSubst_of_constantCoeff_zero h0)) Q
/-- **Quadratic Taylor remainder at ζ**: this is what makes the new error of the Newton step quadratic. -/
theorem zeta_taylor_two : nc (Wb (ρ * θ)) (subst (ζ + η) Q - subst ζ Q - ∑ i, η i * subst ζ (D i Q)) ≤
    loss ι θ * ENNReal.ofReal (2 ^ Fintype.card ι * (2 * x) ^ 2) * nc (Wn ρ₁) Q :=
  taylor_two (isW_ball (by positivity)) hρ.le (hρ.trans_le (le_trans (le_add_of_nonneg_right (by positivity)) hr)) hy hr x0 x1
    (lemma_two h hρ hs t0 t1) hη h.hasSubst (h.hasSubst.add (hasSubst_of_constantCoeff_zero h0)) Q
end

/-- Lemma 2 is not vacuous: it applies to ζ = (z+w)/2 at every radius. -/
theorem lemma_two_model [Nonempty ι] {ρ θ : ℝ} (hρ : 0 < ρ) (t0 : 0 ≤ θ) (t1 : θ < 1) (Q : Ser ι) :
    nc (Wb (ρ * θ)) (subst (model (ι := ι)) Q) ≤ loss ι θ * nc (Wn ρ) Q :=
  comp_zeta model_adapted hρ (by rw [model_small]; exact zero_le) t0 t1 Q
end Treschev.N
#print axioms Treschev.N.zeta_taylor_zero
#print axioms Treschev.N.zeta_taylor_one
#print axioms Treschev.N.zeta_taylor_two
#print axioms Treschev.N.comp_zeta_D
#print axioms Treschev.N.lemma_two_model
