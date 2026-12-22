import Mathlib

/-! Lemma 1(a): the adapted coordinate maps the polydisc into the disc of the same radius. -/
namespace Treschev

/-- Midpoint and half-difference in shifted coordinates, μ = λ^{1/2}. -/
noncomputable def mid (φ : ℂ → ℂ → ℂ) (μ z w : ℂ) : ℂ := (φ (μ⁻¹ * z) (μ * w) + φ (μ * z) (μ⁻¹ * w)) / 2
noncomputable def dif (φ : ℂ → ℂ → ℂ) (μ z w : ℂ) : ℂ := (φ (μ⁻¹ * z) (μ * w) - φ (μ * z) (μ⁻¹ * w)) / 2

variable {φ : ℂ → ℂ → ℂ} (μ : ℂ)

theorem mid_symm (h : ∀ z w, φ z w = φ w z) (z w : ℂ) : mid φ μ w z = mid φ μ z w := by
  unfold mid; rw [h (μ⁻¹ * w), h (μ * w), add_comm]

theorem dif_antisymm (h : ∀ z w, φ z w = φ w z) (z w : ℂ) : dif φ μ w z = -dif φ μ z w := by
  unfold dif; rw [h (μ⁻¹ * w), h (μ * w)]; ring

theorem dif_diag (h : ∀ z w, φ z w = φ w z) (z : ℂ) : dif φ μ z z = 0 := by
  have := dif_antisymm μ h z z
  exact self_eq_neg.mp this

theorem mid_odd (h : ∀ z w, φ (-z) (-w) = -φ z w) (z w : ℂ) : mid φ μ (-z) (-w) = -mid φ μ z w := by
  unfold mid; simp only [mul_neg, h]; ring

/-- An even C² function vanishing at 0 is bounded by its second derivative: this is
the divisibility of ζ-(z+w)/2 by (z-w)², with a bound on the quotient. -/
theorem even_bound (G G' G'' : ℝ → ℂ) (M : ℝ)
    (h1 : ∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt G (G' u) u)
    (h2 : ∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt G' (G'' u) u)
    (hM : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ‖G'' u‖ ≤ M)
    (even : ∀ u, G (-u) = G u) (h0 : G 0 = 0) : ‖G 1‖ ≤ M := by
  have m0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have m1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have g0 : G' 0 = 0 := by
    have a := h1 0 m0
    have b : HasDerivAt (fun u => G (-u)) (-G' 0) 0 := by
      have a' : HasDerivAt G (G' 0) (-0 : ℝ) := by simpa using a
      have c' : HasDerivAt (fun u => G (-u)) ((-1 : ℝ) • G' 0) 0 :=
        a'.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      exact c'.congr_deriv (by simp)
    have c : (fun u => G (-u)) = G := funext even
    rw [c] at b
    exact self_eq_neg.mp (a.unique b)
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 m0)
  have b1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖G' u‖ ≤ M := fun u hu => by
    have mu : u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
    have := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (h2 x hx).hasDerivWithinAt) hM m0 mu
    rw [g0, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hu.1] at this
    nlinarith [hu.2]
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := G) (f' := G')
    (fun x (hx : x ∈ Set.Icc (0 : ℝ) 1) => (h1 x ⟨by linarith [hx.1], hx.2⟩).hasDerivWithinAt) b1
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [h0] using this

/-- On the torus |z|=|w|=ρ the term (z-w)²k is absorbed by the curvature of the circle. -/
theorem torus_bound (ρ : ℝ) (hρ : 0 < ρ) (z w k : ℂ) (hz : ‖z‖ = ρ) (hw : ‖w‖ = ρ)
    (hk : ‖k‖ * (8 * ρ) ≤ 1) : ‖(z + w) / 2 + (z - w) ^ 2 * k‖ ≤ ρ := by
  have par := parallelogram_law_with_norm ℝ z w
  rw [hz, hw] at par
  have h1 := norm_add_le ((z + w) / 2) ((z - w) ^ 2 * k)
  rw [norm_mul, norm_pow, norm_div, Complex.norm_ofNat] at h1
  have hs : ‖z + w‖ / 2 ≤ ρ - ‖z - w‖ ^ 2 / (8 * ρ) := by
    rw [le_sub_iff_add_le, div_add_div _ _ two_ne_zero (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖z + w‖ - 2 * ρ)]
  have hk' : ‖z - w‖ ^ 2 * ‖k‖ ≤ ‖z - w‖ ^ 2 / (8 * ρ) := by
    rw [le_div_iff₀ (by positivity), mul_assoc]
    exact mul_le_of_le_one_right (sq_nonneg _) hk
  linarith

/-- Maximum principle on the bidisc. -/
theorem bidisc_max (ρ C : ℝ) (hρ : 0 < ρ) (f : ℂ → ℂ → ℂ)
    (h1 : ∀ w, ‖w‖ ≤ ρ → DiffContOnCl ℂ (fun z => f z w) (Metric.ball 0 ρ))
    (h2 : ∀ z, ‖z‖ ≤ ρ → DiffContOnCl ℂ (fun w => f z w) (Metric.ball 0 ρ))
    (hb : ∀ z w, ‖z‖ = ρ → ‖w‖ = ρ → ‖f z w‖ ≤ C) (z w : ℂ) (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    ‖f z w‖ ≤ C := by
  have fr : ∀ x : ℂ, x ∈ frontier (Metric.ball (0 : ℂ) ρ) → ‖x‖ = ρ := fun x hx => by
    rw [frontier_ball _ hρ.ne'] at hx; simpa using hx
  have cl : ∀ x : ℂ, ‖x‖ ≤ ρ → x ∈ closure (Metric.ball (0 : ℂ) ρ) := fun x hx => by
    rw [closure_ball _ hρ.ne']; simpa using hx
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball (h1 w hw)
    (fun z' hz' => ?_) (cl z hz)
  exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball (h2 z' (fr z' hz').le)
    (fun w' hw' => hb z' w' (fr z' hz') (fr w' hw')) (cl w hw)

/-- **Lemma 1(a).** No loss of radius. -/
theorem adapted_maps_to_disc (ρ : ℝ) (hρ : 0 < ρ) (ζ k : ℂ → ℂ → ℂ)
    (h1 : ∀ w, ‖w‖ ≤ ρ → DiffContOnCl ℂ (fun z => ζ z w) (Metric.ball 0 ρ))
    (h2 : ∀ z, ‖z‖ ≤ ρ → DiffContOnCl ℂ (fun w => ζ z w) (Metric.ball 0 ρ))
    (hζ : ∀ z w, ‖z‖ = ρ → ‖w‖ = ρ → ζ z w = (z + w) / 2 + (z - w) ^ 2 * k z w)
    (hk : ∀ z w, ‖z‖ = ρ → ‖w‖ = ρ → ‖k z w‖ * (8 * ρ) ≤ 1)
    (z w : ℂ) (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) : ‖ζ z w‖ ≤ ρ :=
  bidisc_max ρ ρ hρ ζ h1 h2 (fun z w a b => by
    rw [hζ z w a b]; exact torus_bound ρ hρ z w _ a b (hk z w a b)) z w hz hw

end Treschev
