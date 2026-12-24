import Treschev.StepT
import Treschev.Weighted
set_option linter.deprecated false

/-! The constants of the problem as functions of θ, and the first approximation. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-- μ = e^{iθ/2} -/
noncomputable def mu (θ : ℝ) : ℂ := Complex.exp ((θ / 2 : ℝ) * Complex.I)
/-- κ = 1/(2c₀), c₀ = cos(θ/2) -/
noncomputable def ka (θ : ℝ) : ℂ := 1 / (2 * (Real.cos (θ / 2) : ℝ))
/-- ω₀ = h₀(λ⁻¹ - λ), h₀ = 1/(4c₀²) -/
noncomputable def om0 (θ : ℝ) : ℂ := ka θ ^ 2 * ((mu θ * mu θ)⁻¹ - mu θ * mu θ)
/-- q° = 1 + 2s₀²x², s₀ = sin(θ/2) -/
noncomputable def q0 (θ : ℝ) : PowerSeries ℂ := 1 + PowerSeries.C ((2 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) * PowerSeries.X ^ 2
/-- χ° = z + w -/
noncomputable def chi0 : DS := zz + ww

theorem par_of_odd {φ : DS} (h : OddS φ) : par φ = -φ := ext_cf fun p => by
  rw [par, cf_mult, cf_neg]
  rcases Nat.even_or_odd (p.1 + p.2) with e | o
  · rw [h p e]; simp
  · rw [o.neg_one_pow]; ring
theorem even_of_par {F : DS} (h : par F = -F) : OddS F := fun p hp => by
  have := congrArg (fun F => cf F p) h
  simp only [par, cf_mult, cf_neg, hp.neg_one_pow, one_mul] at this
  have h2 : (2 : ℂ) * cf F p = 0 := by linear_combination this
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
theorem dio_ne {lam : ℂ} {γ τ : ℝ} (hγ : 0 < γ) (hd : Dio lam γ τ) (s : ℤ) (hs : s ≠ 0) : lam ^ s ≠ 1 := fun h => by
  have := hd s hs
  rw [h, sub_self, norm_zero] at this
  have q : (0 : ℝ) < |(s : ℝ)| := abs_pos.mpr (by exact_mod_cast hs)
  have : 0 < γ * |(s : ℝ)| ^ (-τ) := by positivity
  linarith

variable {θ : ℝ}
theorem mu_norm : ‖mu θ‖ = 1 := by rw [mu]; exact Complex.norm_exp_ofReal_mul_I _
theorem mu_ne : mu θ ≠ 0 := Complex.exp_ne_zero _
theorem mu_add : mu θ + (mu θ)⁻¹ = 2 * (Real.cos (θ / 2) : ℝ) := by
  rw [mu, ← Complex.exp_neg, Complex.ofReal_cos, Complex.two_cos, neg_mul]
theorem ka_mu (hθ : Real.cos (θ / 2) ≠ 0) : ka θ * (mu θ + (mu θ)⁻¹) = 1 := by
  have c0 : ((Real.cos (θ / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hθ
  rw [mu_add, ka]; field_simp
theorem ka_ne (hθ : Real.cos (θ / 2) ≠ 0) : ka θ ≠ 0 := fun h => by
  have := ka_mu hθ; rw [h, zero_mul] at this; exact zero_ne_one this
theorem om0_ne {γ τ : ℝ} (hθ : Real.cos (θ / 2) ≠ 0) (hγ : 0 < γ) (hd : Dio (mu θ * mu θ) γ τ) : om0 θ ≠ 0 := by
  have l0 : mu θ * mu θ ≠ 0 := mul_ne_zero mu_ne mu_ne
  refine mul_ne_zero (pow_ne_zero 2 (ka_ne hθ)) fun h => dio_ne hγ hd 2 (by norm_num) ?_
  have : (mu θ * mu θ) * (mu θ * mu θ) = 1 := by
    have e := inv_mul_cancel₀ l0; rwa [sub_eq_zero.mp h] at e
  rw [show (2 : ℤ) = 1 + 1 by norm_num, zpow_add₀ l0, zpow_one, this]
theorem mm_chi0 (hθ : Real.cos (θ / 2) ≠ 0) : mm (ka θ) (mu θ) chi0 = K (1 / 2) * (zz + ww) := ext_cf fun p => by
  have k := ka_mu hθ
  rw [mm, kk, chi0, cf_K_mul, cf_K_mul, cf_add, cf_rot, cf_rot, cf_add, ← pow_one zz, ← pow_one ww, cf_Xpow, cf_wpow]
  by_cases h1 : p = (1, 0)
  · subst h1; simp; linear_combination k / 2
  · by_cases h2 : p = (0, 1)
    · subst h2; simp; linear_combination k / 2
    · rw [if_neg h1, if_neg h2]; simp
theorem coeff_q0 (i : ℕ) : coeff i (q0 θ) = if i = 0 then 1 else if i = 2 then ((2 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) else 0 := by
  rw [q0, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_one]
  rcases i with _ | _ | _ | i <;> simp

end Treschev
