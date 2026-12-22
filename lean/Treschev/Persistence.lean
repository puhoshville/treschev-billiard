import Treschev.Newton
set_option linter.deprecated false

/-! Persistence of the smallness hypotheses of Lemma 1 along the iteration (section 5 of the text). -/
open Finset Metric
namespace Treschev

/-- v' close to c on a convex set ⇒ v is bi-Lipschitz from below. -/
theorem lower_lipschitz (v v' : ℂ → ℂ) (c : ℂ) (S : Set ℂ) (hS : Convex ℝ S)
    (hv : ∀ x ∈ S, HasDerivAt v (v' x) x) (hc : ∀ x ∈ S, ‖v' x - c‖ ≤ ‖c‖ / 2) (a b : ℂ)
    (ha : a ∈ S) (hb : b ∈ S) : ‖c‖ / 2 * ‖a - b‖ ≤ ‖v a - v b‖ := by
  have h := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => v x - c * x) (f' := fun x => v' x - c)
    (fun x hx => by
      have d : HasDerivAt (fun x => v x - c * x) (v' x - c * 1) x := (hv x hx).sub ((hasDerivAt_id x).const_mul c)
      rw [mul_one] at d; exact d.hasDerivWithinAt) hc hb ha
  have e : c * (a - b) = (v a - v b) - ((v a - c * a) - (v b - c * b)) := by ring
  have h2 : ‖c‖ * ‖a - b‖ ≤ ‖v a - v b‖ + ‖c‖ / 2 * ‖a - b‖ := by
    rw [← norm_mul, e]; exact (norm_sub_le _ _).trans (by gcongr)
  linarith

/-- Stability of the root: if v(ζ) misses the new target by at most e, the new root exists within e/κ. -/
theorem root_stability (v : ℂ → ℂ) (ζ t : ℂ) (r κ e : ℝ) (hr : 0 < r) (hκ : 0 < κ)
    (hd : DiffContOnCl ℂ v (ball ζ r))
    (hl : ∀ a ∈ closedBall ζ r, ∀ b ∈ closedBall ζ r, κ * ‖a - b‖ ≤ ‖v a - v b‖)
    (he : ‖v ζ - t‖ ≤ e) (hs : 2 * e < κ * r) :
    ∃ ζ' ∈ closedBall ζ r, v ζ' = t ∧ ‖ζ' - ζ‖ ≤ e / κ := by
  have mz : ζ ∈ closedBall ζ r := mem_closedBall_self hr.le
  have sph : ∀ z ∈ sphere ζ r, κ * r ≤ ‖v z - v ζ‖ := fun z hz => by
    have := hl z (sphere_subset_closedBall hz) ζ mz
    rwa [mem_sphere_iff_norm.mp hz] at this
  have freq : ∃ᶠ z in nhds ζ, v z ≠ v ζ := by
    have h1 : ∀ᶠ z in nhdsWithin ζ {ζ}ᶜ, v z ≠ v ζ := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds ζ hr)] with z hz hz' h
      have := hl z hz' ζ mz
      rw [h, sub_self, norm_zero] at this
      have p : 0 < ‖z - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
      nlinarith [mul_pos hκ p]
    exact h1.frequently.filter_mono nhdsWithin_le_nhds
  have sub := hd.ball_subset_image_closedBall hr sph freq
  obtain ⟨z, hz, hzt⟩ := sub (show t ∈ ball (v ζ) (κ * r / 2) by
    rw [mem_ball, dist_comm, dist_eq_norm]; linarith)
  refine ⟨z, hz, hzt, ?_⟩
  rw [le_div_iff₀ hκ]
  have := hl z hz ζ mz
  rw [hzt, norm_sub_rev t] at this; linarith

/-- Passing from the sup norm to the weighted ℓ¹ norm: Σ (N+1)^4 x^N ≤ 24/(1-x)^5. -/
theorem weight_sum (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    Summable (fun N : ℕ => ((N : ℝ) + 1) ^ 4 * x ^ N) ∧ ∑' N : ℕ, ((N : ℝ) + 1) ^ 4 * x ^ N ≤ 24 / (1 - x) ^ 5 := by
  have hx : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  have s := (summable_choose_mul_geometric_of_norm_lt_one 4 hx).mul_left 24
  have t := tsum_choose_mul_geometric_of_norm_lt_one 4 hx
  have le : ∀ N : ℕ, ((N : ℝ) + 1) ^ 4 * x ^ N ≤ 24 * (((N + 4).choose 4 : ℕ) * x ^ N) := fun N => by
    have c : (24 : ℝ) * ((N + 4).choose 4 : ℕ) = (N + 1) * (N + 2) * (N + 3) * (N + 4) := by
      have := Nat.ascFactorial_eq_factorial_mul_choose N 4
      simp [Nat.ascFactorial, Nat.factorial] at this
      have h : (((N + 3 + 1) * ((N + 2 + 1) * ((N + 1 + 1) * (N + 1))) : ℕ) : ℝ) = ((24 * (N + 4).choose 4 : ℕ) : ℝ) := by
        rw [← this]
      push_cast at h; linarith
    rw [← mul_assoc, c]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have : ((N : ℝ) + 1) ^ 4 ≤ (N + 1) * (N + 2) * (N + 3) * (N + 4) := by
      have : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
      nlinarith [sq_nonneg (N : ℝ)]
    gcongr
  have s' := Summable.of_nonneg_of_le (fun N => by positivity) le s
  refine ⟨s', (s'.tsum_le_tsum le s).trans_eq ?_⟩
  rw [tsum_mul_left, t]; ring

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

/-- **Persistence.** Errors: ε_{n+1} ≤ K aⁿ ε_n². A monitored quantity grows by at most L a'ⁿ ε_n with a' ≤ a.
Then its total growth is at most 2(L/K)·y₀, y₀ = K a ε₀, for all n. -/
theorem persistence (ε Z : ℕ → ℝ) (K L a a' : ℝ) (hK : 0 < K) (hL : 0 ≤ L) (ha : 1 ≤ a) (ha' : 0 ≤ a') (haa : a' ≤ a)
    (h0 : ∀ n, 0 ≤ ε n) (hε : ∀ n, ε (n + 1) ≤ K * a ^ n * ε n ^ 2) (hy : K * a * ε 0 ≤ 1 / 2)
    (hZ : ∀ n, Z (n + 1) ≤ Z n + L * a' ^ n * ε n) (n : ℕ) :
    Z n ≤ Z 0 + 2 * (L / K) * (K * a * ε 0) := by
  have y0 : 0 ≤ K * a * ε 0 := mul_nonneg (by positivity) (h0 0)
  have inc : ∀ n, L * a' ^ n * ε n ≤ L / K * (K * a * ε 0) ^ (2 ^ n) := fun n => by
    have a1 := newton_iteration ε K a hK ha h0 hε n
    have a2 : a' ^ n ≤ a ^ (n + 1) := (pow_le_pow_left₀ ha' haa n).trans (pow_le_pow_right₀ ha (by omega))
    calc L * a' ^ n * ε n ≤ L * a ^ (n + 1) * ε n := by have := h0 n; gcongr
      _ = L / K * (K * a ^ (n + 1) * ε n) := by field_simp
      _ ≤ _ := by gcongr
  have tot : ∀ n, Z n ≤ Z 0 + L / K * ∑ k ∈ range n, (K * a * ε 0) ^ (2 ^ k) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add]; linarith [hZ n, inc n]
  have := mul_le_mul_of_nonneg_left (sum_double_exp _ y0 hy n) (div_nonneg hL hK.le)
  linarith [tot n]

end Treschev
