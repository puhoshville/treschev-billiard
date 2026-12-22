import Treschev.Wiener
import Treschev.Trig
import Treschev.Columns
set_option linter.deprecated false

/-! The adapted coordinate ζ and the factor e = cos d on the torus. -/
open Finset PowerSeries MeasureTheory
open scoped ENNReal
namespace Treschev

/-- Hypotheses of Lemma 1: `ζ` symmetric, odd, ζ(z,z)=z; `e` symmetric, even, e(z,z)=1;
both close to their leading parts in a weighted ℓ¹ norm on the bidisc of radius ρ. -/
structure Adapted (ζ e : DS) (ρ ε : ℝ) : Prop where
  rho_pos : 0 < ρ
  eps_nonneg : 0 ≤ ε
  zsymm : ∀ p : ℕ × ℕ, cf ζ p.swap = cf ζ p
  zodd : ∀ p : ℕ × ℕ, Even (p.1 + p.2) → cf ζ p = 0
  zdiag : ∀ N, ∑ p ∈ antidiagonal N, cf ζ p = if N = 1 then 1 else 0
  esymm : ∀ p : ℕ × ℕ, cf e p.swap = cf e p
  eeven : ∀ p : ℕ × ℕ, Odd (p.1 + p.2) → cf e p = 0
  ediag : ∀ N, ∑ p ∈ antidiagonal N, cf e p = if N = 0 then 1 else 0
  zsmall : ∑' N : ℕ, ∑ p ∈ antidiagonal (N + 2), ‖cf ζ p‖ₑ * ENNReal.ofReal (ρ ^ (N + 1) * ((N : ℝ) + 3) ^ 3)
    ≤ ENNReal.ofReal ε
  esmall : ∑' N : ℕ, ∑ p ∈ antidiagonal (N + 1), ‖cf e p‖ₑ * ENNReal.ofReal (ρ ^ (N + 1) * ((N : ℝ) + 2) ^ 3)
    ≤ ENNReal.ofReal ε

/-- cos((j-k)b) as a complex number -/
noncomputable def cs (p : ℕ × ℕ) (b : ℝ) : ℂ := ((Real.cos (((p.1 : ℝ) - p.2) * b) : ℝ) : ℂ)

noncomputable def Xb (ζ : DS) (ρ b : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun N => (ρ : ℂ) ^ N * ∑ p ∈ antidiagonal (N + 1), cf ζ p * cs p b
noncomputable def Eb (e : DS) (ρ b : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun N => (ρ : ℂ) ^ N * ∑ p ∈ antidiagonal N, cf e p * cs p b

/-- Restriction to the torus. -/
noncomputable def Tor (ρ b : ℝ) (F : DS) : PowerSeries ℂ :=
  Phi (ρ * Complex.exp (b * Complex.I)) (ρ * Complex.exp (-(b * Complex.I))) F

theorem coeff_Tor (ρ b : ℝ) (F : DS) (N : ℕ) : PowerSeries.coeff N (Tor ρ b F) =
    (ρ : ℂ) ^ N * ∑ p ∈ antidiagonal N, cf F p *
      (Complex.exp (b * Complex.I) ^ p.1 * Complex.exp (-(b * Complex.I)) ^ p.2) := by
  simp only [Tor, Phi, coeff_mk, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← HasAntidiagonal.mem_antidiagonal.mp hp, mul_pow, mul_pow, pow_add]; ring

variable {ζ e : DS} {ρ ε : ℝ}

theorem Tor_z (h : Adapted ζ e ρ ε) (b : ℝ) :
    Tor ρ b ζ = PowerSeries.X * (PowerSeries.C (ρ : ℂ) * Xb ζ ρ b) := by
  ext N
  rcases N with _ | N
  · rw [coeff_Tor]; simp [h.zodd (0, 0) (by simp)]
  · rw [coeff_Tor, symm_sum _ h.zsymm, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    simp only [Xb, coeff_mk, cs]; rw [pow_succ]; ring

theorem Tor_e (h : Adapted ζ e ρ ε) (b : ℝ) : Tor ρ b e = Eb e ρ b := by
  ext N; rw [coeff_Tor, symm_sum _ h.esymm]; simp only [Eb, coeff_mk, cs]

theorem term_bound (c : ℕ × ℕ → ℂ) (M N : ℕ) (t s ρ : ℝ) (hρ : 0 < ρ)
    (h0 : ∑ p ∈ antidiagonal M, c p = 0)
    (hc : ∀ p ∈ antidiagonal M, c p = 0 ∨ |Real.cos (((p.1 : ℝ) - p.2) * b) - t| ≤ (1 + (M : ℝ)) ^ 2 * s)
    (hs : 0 ≤ s) (hW : 1 + 2 * (N : ℝ) ≤ (1 + M) ^ 2) :
    W N * ‖(ρ : ℂ) ^ N * ∑ p ∈ antidiagonal M, c p * cs p b‖ₑ ≤
      (∑ p ∈ antidiagonal M, ‖c p‖ₑ * ENNReal.ofReal (ρ ^ N * ((M : ℝ) + 1) ^ 3)) * ENNReal.ofReal s := by
  have e1 : ∑ p ∈ antidiagonal M, c p * cs p b = ∑ p ∈ antidiagonal M, c p * (cs p b - t) := by
    simp only [mul_sub, sum_sub_distrib]; rw [← sum_mul, h0]; simp
  have hrt : √(1 + 2 * (N : ℝ)) ≤ 1 + M := by
    rw [Real.sqrt_le_left (by positivity)]; exact hW
  rw [e1, mul_sum, sum_mul]
  refine (mul_le_mul' (le_refl (W N)) (enorm_sum_le _ _)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rcases hc p hp with h | h
  · simp [h]
  · have hn : ‖cs p b - t‖ₑ ≤ ENNReal.ofReal ((1 + (M : ℝ)) ^ 2 * s) := by
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      unfold cs; rw [← Complex.ofReal_sub, Complex.norm_real]; exact h
    have hr : ‖(ρ : ℂ) ^ N‖ₑ = ENNReal.ofReal (ρ ^ N) := by
      rw [← ofReal_norm, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    rw [enorm_mul, enorm_mul, hr]
    calc _ ≤ W N * (ENNReal.ofReal (ρ ^ N) * (‖c p‖ₑ * ENNReal.ofReal ((1 + (M : ℝ)) ^ 2 * s))) := by gcongr
      _ = ‖c p‖ₑ * ENNReal.ofReal (√(1 + 2 * (N : ℝ)) * (ρ ^ N * ((1 + (M : ℝ)) ^ 2 * s))) := by
          unfold W
          generalize (1 + (M : ℝ)) ^ 2 * s = A
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul (pow_nonneg hρ.le N)]; ring
      _ ≤ ‖c p‖ₑ * ENNReal.ofReal (ρ ^ N * ((M : ℝ) + 1) ^ 3 * s) := by
          refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
          have := mul_le_mul_of_nonneg_right hrt
            (by positivity : 0 ≤ ρ ^ N * ((1 + (M : ℝ)) ^ 2 * s))
          refine this.trans (le_of_eq ?_); ring
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity), mul_assoc]

theorem nrm_split (f : PowerSeries ℂ) (h0 : PowerSeries.coeff 0 f = 0) :
    nrm f = ∑' N : ℕ, W (N + 1) * ‖PowerSeries.coeff (N + 1) f‖ₑ := by
  have := tsum_eq_zero_add' (M := ℝ≥0∞) (f := fun N : ℕ => W N * ‖PowerSeries.coeff N f‖ₑ) ENNReal.summable
  unfold nrm; rw [this, h0]; simp

theorem X_close (h : Adapted ζ e ρ ε) (b : ℝ) :
    nrm (Xb ζ ρ b - PowerSeries.C ((Real.cos b : ℝ) : ℂ)) ≤ ENNReal.ofReal (ε * Real.sin b ^ 2) := by
  have z0 : PowerSeries.coeff 0 (Xb ζ ρ b - PowerSeries.C ((Real.cos b : ℝ) : ℂ)) = 0 := by
    have d := h.zdiag 1
    simp only [Xb, map_sub, coeff_mk, pow_zero, one_mul]
    rw [Finset.sum_congr rfl (fun p hp => show cf ζ p * cs p b = cf ζ p * ((Real.cos b : ℝ) : ℂ) from ?_),
      ← sum_mul, d]
    · simp
    · have hp' := HasAntidiagonal.mem_antidiagonal.mp hp
      have : p = (0, 1) ∨ p = (1, 0) := by
        rcases p with ⟨i, j⟩; simp only [Prod.mk.injEq] at hp' ⊢; omega
      rcases this with rfl | rfl <;> simp [cs]
  rw [nrm_split _ z0, ENNReal.ofReal_mul h.eps_nonneg]
  refine le_trans ?_ (mul_le_mul' h.zsmall le_rfl)
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun N => ?_
  have cc : PowerSeries.coeff (N + 1) (Xb ζ ρ b - PowerSeries.C ((Real.cos b : ℝ) : ℂ)) =
      (ρ : ℂ) ^ (N + 1) * ∑ p ∈ antidiagonal (N + 2), cf ζ p * cs p b := by
    simp [Xb, PowerSeries.coeff_C]
  rw [cc]
  have := term_bound (b := b) (cf ζ) (N + 2) (N + 1) (Real.cos b) (Real.sin b ^ 2) ρ h.rho_pos
    (by rw [h.zdiag]; simp) (fun p hp => by
      have hp' := HasAntidiagonal.mem_antidiagonal.mp hp
      rcases Nat.even_or_odd (p.1 + p.2) with hh | hh
      · exact Or.inl (h.zodd p hh)
      · right; rw [← hp']; exact cos_odd p.1 p.2 hh b) (sq_nonneg _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N])
  have hc : ((N + 2 : ℕ) : ℝ) + 1 = (N : ℝ) + 3 := by push_cast; ring
  rw [hc] at this; exact this

theorem E_close (h : Adapted ζ e ρ ε) (b : ℝ) :
    nrm (Eb e ρ b - 1) ≤ ENNReal.ofReal (ε * Real.sin b ^ 2) := by
  have z0 : PowerSeries.coeff 0 (Eb e ρ b - 1) = 0 := by
    have d := h.ediag 0
    simp [Eb, cs] at d ⊢
    rw [d]; simp
  rw [nrm_split _ z0, ENNReal.ofReal_mul h.eps_nonneg]
  refine le_trans ?_ (mul_le_mul' h.esmall le_rfl)
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun N => ?_
  have cc : PowerSeries.coeff (N + 1) (Eb e ρ b - 1) =
      (ρ : ℂ) ^ (N + 1) * ∑ p ∈ antidiagonal (N + 1), cf e p * cs p b := by
    simp [Eb, PowerSeries.coeff_one]
  rw [cc]
  have := term_bound (b := b) (cf e) (N + 1) (N + 1) 1 (Real.sin b ^ 2) ρ h.rho_pos
    (by rw [h.ediag]; simp) (fun p hp => by
      have hp' := HasAntidiagonal.mem_antidiagonal.mp hp
      rcases Nat.even_or_odd (p.1 + p.2) with hh | hh
      · right; rw [← hp']; exact cos_even p.1 p.2 hh b
      · exact Or.inl (h.eeven p hh)) (sq_nonneg _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N])
  have hc : ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 := by push_cast; ring
  rw [hc] at this; exact this

/-- Real-variable estimate behind the uniform column bound. -/
theorem scalar_bound (n : ℕ) (ε s : ℝ) (hε : 0 ≤ ε) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    ((2 * n + 1 + 1 : ℕ) : ℝ) * (ε * s) * (1 - s / 4) ^ (2 * n + 1) + (1 - s / 4) ^ (2 * n + 1 + 1) * (ε * s)
      ≤ 24 * ε * Real.exp (-(((n + 1 : ℕ) : ℝ) * s / 8)) := by
  have r0 : 0 ≤ 1 - s / 4 := by linarith
  have r1 : 1 - s / 4 ≤ 1 := by linarith
  have a1 : (1 - s / 4) ^ (2 * n + 1) ≤ (1 - s / 4) ^ (n + 1) := pow_le_pow_of_le_one r0 r1 (by omega)
  have a2 : (1 - s / 4) ^ (2 * n + 1 + 1) ≤ (1 - s / 4) ^ (n + 1) := pow_le_pow_of_le_one r0 r1 (by omega)
  have a3 := pow_le_exp s (by linarith) (n + 1)
  set y : ℝ := ((n + 1 : ℕ) : ℝ) * s with hy
  have y0 : 0 ≤ y := by positivity
  have a4 : y ≤ 8 * Real.exp (y / 8) := by linarith [Real.add_one_le_exp (y / 8)]
  have a5 : Real.exp (y / 8) * Real.exp (-(y / 4)) = Real.exp (-(y / 8)) := by
    rw [← Real.exp_add]; congr 1; ring
  have key : y * Real.exp (-(y / 4)) ≤ 8 * Real.exp (-(y / 8)) := by
    rw [← a5, ← mul_assoc]; gcongr
  have hes : 0 ≤ ε * s := by positivity
  calc _ ≤ ((2 * n + 1 + 1 : ℕ) : ℝ) * (ε * s) * Real.exp (-(y / 4)) + Real.exp (-(y / 4)) * (ε * s) := by
        gcongr
        · exact a1.trans a3
        · exact a2.trans a3
    _ ≤ 3 * ε * (y * Real.exp (-(y / 4))) := by
        have : ((2 * n + 1 + 1 : ℕ) : ℝ) * s + s ≤ 3 * y := by
          rw [hy]; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) s0]
        have := mul_le_mul_of_nonneg_left this (mul_nonneg hε (Real.exp_pos (-(y / 4))).le)
        nlinarith
    _ ≤ 3 * ε * (8 * Real.exp (-(y / 8))) := by gcongr
    _ = _ := by ring

/-- Pointwise bound on the torus, in the weighted norm. -/
theorem point_bound (h : Adapted ζ e ρ ε) (hε : ε ≤ 1 / 4) (n : ℕ) (b : ℝ) :
    nrm (Xb ζ ρ b ^ (2 * n) * Eb e ρ b - PowerSeries.C (((Real.cos b : ℝ) : ℂ) ^ (2 * n))) ≤
      ENNReal.ofReal (24 * ε * Real.exp (-((n : ℝ) * Real.sin b ^ 2 / 8))) := by
  set s := Real.sin b ^ 2 with hs
  have s0 : 0 ≤ s := sq_nonneg _
  have s1 : s ≤ 1 := Real.sin_sq_le_one b
  have hx := X_close h b
  have he := E_close h b
  have e0 := h.eps_nonneg
  rcases n with _ | n
  · simp only [mul_zero, pow_zero, one_mul, map_one]
    refine he.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, Real.exp_zero, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left s1 e0]
  · set c := PowerSeries.C ((Real.cos b : ℝ) : ℂ) with hc
    have R0 : 0 ≤ 1 - s / 4 := by linarith
    have ac := abs_cos_le b
    have nc : nrm c ≤ ENNReal.ofReal (1 - s / 4) := by
      rw [hc, nrm_C, ← ofReal_norm, Complex.norm_real]
      apply ENNReal.ofReal_le_ofReal; rw [Real.norm_eq_abs]; linarith
    have nx : nrm (Xb ζ ρ b) ≤ ENNReal.ofReal (1 - s / 4) := by
      have : Xb ζ ρ b = c + (Xb ζ ρ b - c) := by ring
      rw [this]
      refine (nrm_add _ _).trans ?_
      have nc' : nrm c ≤ ENNReal.ofReal (1 - s / 2) := by
        rw [hc, nrm_C, ← ofReal_norm, Complex.norm_real]
        exact ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact ac)
      refine (add_le_add nc' hx).trans ?_
      rw [← ENNReal.ofReal_add (by linarith) (by positivity)]
      apply ENNReal.ofReal_le_ofReal; nlinarith [mul_le_mul_of_nonneg_right hε s0]
    have split : Xb ζ ρ b ^ (2 * (n + 1)) * Eb e ρ b - PowerSeries.C (((Real.cos b : ℝ) : ℂ) ^ (2 * (n + 1))) =
        (Xb ζ ρ b ^ (2 * n + 1 + 1) - c ^ (2 * n + 1 + 1)) + Xb ζ ρ b ^ (2 * n + 1 + 1) * (Eb e ρ b - 1) := by
      rw [map_pow, ← hc, show 2 * (n + 1) = 2 * n + 1 + 1 by ring]; ring
    rw [split]
    refine (nrm_add _ _).trans ?_
    have b1 := nrm_pow_sub _ _ _ _ nx nc hx (2 * n + 1)
    have b2 := (nrm_mul (Xb ζ ρ b ^ (2 * n + 1 + 1)) (Eb e ρ b - 1)).trans
      (mul_le_mul' (nrm_pow_le _ _ nx (2 * n + 1 + 1)) he)
    refine (add_le_add b1 b2).trans ?_
    have cast : ((2 * n + 1 : ℕ) : ℝ≥0∞) + 1 = ENNReal.ofReal ((2 * n + 1 + 1 : ℕ) : ℝ) := by
      rw [ENNReal.ofReal_natCast]; push_cast; ring
    rw [cast, ← ENNReal.ofReal_pow R0, ← ENNReal.ofReal_pow R0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (scalar_bound n ε s e0 s0 s1)

end Treschev
