import Mathlib

/-! Double formal series, restriction to the torus, and the weighted Wiener norm. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-- Formal series in z, w. -/
abbrev DS := PowerSeries (PowerSeries ℂ)
/-- Coefficient of z^j w^k. -/
noncomputable def cf (F : DS) (p : ℕ × ℕ) : ℂ := PowerSeries.coeff p.2 (PowerSeries.coeff p.1 F)

theorem cf_mul (F G : DS) (p : ℕ × ℕ) :
    cf (F * G) p = ∑ a ∈ antidiagonal p.1, ∑ b ∈ antidiagonal p.2, cf F (a.1, b.1) * cf G (a.2, b.2) := by
  simp [cf, PowerSeries.coeff_mul, map_sum]

/-- Substitution z = xT, w = yT. -/
noncomputable def Phi (x y : ℂ) (F : DS) : PowerSeries ℂ :=
  PowerSeries.mk fun N => ∑ p ∈ antidiagonal N, cf F p * (x ^ p.1 * y ^ p.2)

theorem Phi_mul (x y : ℂ) (F G : DS) : Phi x y (F * G) = Phi x y F * Phi x y G := by
  ext N
  simp only [Phi, PowerSeries.coeff_mul, PowerSeries.coeff_mk, cf_mul, sum_mul, mul_sum]
  simp only [sum_sigma']
  refine sum_bij' (fun s _ => ⟨(s.2.1.1 + s.2.2.1, s.2.1.2 + s.2.2.2), ⟨(s.2.1.2, s.2.2.2), (s.2.1.1, s.2.2.1)⟩⟩)
    (fun s _ => ⟨(s.2.2.1 + s.2.1.1, s.2.2.2 + s.2.1.2), ⟨(s.2.2.1, s.2.1.1), (s.2.2.2, s.2.1.2)⟩⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h
    simp [HasAntidiagonal.mem_antidiagonal]; omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h
    simp [HasAntidiagonal.mem_antidiagonal]; omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨h1, h2, h3⟩ := h; subst h2; subst h3; rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨h1, h2, h3⟩ := h; subst h2; subst h3
    simp only [pow_add]; ring

theorem Phi_one (x y : ℂ) : Phi x y 1 = 1 := by
  ext N
  simp only [Phi, coeff_mk, cf, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos N with rfl | h
  · simp
  · rw [if_neg h.ne']
    refine sum_eq_zero fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : p.1 = 0
    · have : p.2 ≠ 0 := by omega
      simp [h1, PowerSeries.coeff_one, this]
    · simp [h1]

theorem Phi_pow (x y : ℂ) (F : DS) (n : ℕ) : Phi x y (F ^ n) = Phi x y F ^ n := by
  induction n with
  | zero => simp [Phi_one]
  | succ n ih => rw [pow_succ, Phi_mul, ih, pow_succ]

/-- Submultiplicative weight. -/
noncomputable def W (N : ℕ) : ℝ≥0∞ := ENNReal.ofReal √(1 + 2 * (N : ℝ))

theorem W_zero : W 0 = 1 := by simp [W]

theorem W_add (i j : ℕ) : W (i + j) ≤ W i * W j := by
  unfold W
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal; apply Real.sqrt_le_sqrt
  push_cast
  have : (0 : ℝ) ≤ (i : ℝ) * j := by positivity
  nlinarith

/-- Weighted ℓ¹ norm (possibly infinite). -/
noncomputable def nrm (f : PowerSeries ℂ) : ℝ≥0∞ := ∑' N, W N * ‖PowerSeries.coeff N f‖ₑ

theorem nrm_add (f g : PowerSeries ℂ) : nrm (f + g) ≤ nrm f + nrm g := by
  unfold nrm; rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun N => ?_
  rw [map_add, ← mul_add]; gcongr; exact enorm_add_le _ _

theorem nrm_C (a : ℂ) : nrm (PowerSeries.C a) = ‖a‖ₑ := by
  unfold nrm
  rw [tsum_eq_single 0 (fun N h => by simp [PowerSeries.coeff_C, h])]
  simp [W_zero]

theorem nrm_mul (f g : PowerSeries ℂ) : nrm (f * g) ≤ nrm f * nrm g := by
  calc nrm (f * g) ≤ ∑' N, ∑ p ∈ antidiagonal N,
        (W p.1 * ‖PowerSeries.coeff p.1 f‖ₑ) * (W p.2 * ‖PowerSeries.coeff p.2 g‖ₑ) := by
        refine ENNReal.tsum_le_tsum fun N => ?_
        rw [PowerSeries.coeff_mul]
        calc _ ≤ W N * ∑ p ∈ antidiagonal N, ‖PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ₑ := by
              gcongr; exact enorm_sum_le _ _
          _ ≤ _ := by
              rw [mul_sum]
              refine sum_le_sum fun p hp => ?_
              rw [← HasAntidiagonal.mem_antidiagonal.mp hp, enorm_mul]
              calc _ ≤ (W p.1 * W p.2) * (‖PowerSeries.coeff p.1 f‖ₑ * ‖PowerSeries.coeff p.2 g‖ₑ) := by
                    gcongr; exact W_add _ _
                _ = _ := by ring
    _ = nrm f * nrm g := by
        unfold nrm
        rw [← ENNReal.tsum_mul_right]
        simp_rw [← ENNReal.tsum_mul_left]
        have h1 := ENNReal.tsum_prod
          (f := fun a b => (W a * ‖PowerSeries.coeff a f‖ₑ) * (W b * ‖PowerSeries.coeff b g‖ₑ))
        rw [← h1]
        have h2 := (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq
          (fun p : ℕ × ℕ => (W p.1 * ‖PowerSeries.coeff p.1 f‖ₑ) * (W p.2 * ‖PowerSeries.coeff p.2 g‖ₑ))
        rw [← h2]
        have h3 := ENNReal.tsum_sigma (β := fun N : ℕ => {x // x ∈ antidiagonal N})
          (fun (_ : ℕ) p => (W p.1.1 * ‖PowerSeries.coeff p.1.1 f‖ₑ) * (W p.1.2 * ‖PowerSeries.coeff p.1.2 g‖ₑ))
        refine Eq.trans ?_ h3.symm
        refine tsum_congr fun N => ?_
        rw [tsum_fintype]
        exact (Finset.sum_coe_sort (antidiagonal N) (fun p =>
          (W p.1 * ‖PowerSeries.coeff p.1 f‖ₑ) * (W p.2 * ‖PowerSeries.coeff p.2 g‖ₑ))).symm

theorem nrm_pow_le (f : PowerSeries ℂ) (r : ℝ≥0∞) (h : nrm f ≤ r) (n : ℕ) : nrm (f ^ n) ≤ r ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← map_one (PowerSeries.C (R := ℂ)), nrm_C]; simp
  | succ n ih => rw [pow_succ, pow_succ]; exact (nrm_mul _ _).trans (by gcongr)

theorem nrm_pow_sub (f c : PowerSeries ℂ) (r e : ℝ≥0∞) (hf : nrm f ≤ r) (hc : nrm c ≤ r)
    (he : nrm (f - c) ≤ e) (N : ℕ) : nrm (f ^ (N + 1) - c ^ (N + 1)) ≤ (N + 1) * e * r ^ N := by
  induction N with
  | zero => simpa using he
  | succ N ih =>
    have : f ^ (N + 1 + 1) - c ^ (N + 1 + 1) = f * (f ^ (N + 1) - c ^ (N + 1)) + (f - c) * c ^ (N + 1) := by ring
    rw [this]
    refine (nrm_add _ _).trans ?_
    calc _ ≤ r * ((N + 1) * e * r ^ N) + e * r ^ (N + 1) := by
          gcongr
          · exact (nrm_mul _ _).trans (by gcongr)
          · exact (nrm_mul _ _).trans (by gcongr; exact nrm_pow_le _ _ hc _)
      _ = _ := by push_cast; ring

end Treschev
