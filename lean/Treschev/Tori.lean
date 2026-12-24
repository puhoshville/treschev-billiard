import Treschev.Weighted
import Treschev.Trig
import Treschev.Averaging
set_option linter.deprecated false

/-! Restriction of m and e = cos d to the tori z = rξe^{ib}, w = rξe^{-ib}. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-- the leading part of m -/
noncomputable def lin : DS := K (1 / 2) * (zz + ww)

/-- The hypotheses of Section 3: m is symmetric and odd, m(x,x) = x; e is symmetric and even, e(x,x) = 1;
both are close to their leading parts in the weighted norm on radius r. -/
structure Adapted (m e : DS) (r β : ℝ) : Prop where
  rpos : 0 < r
  b0 : 0 ≤ β
  b8 : β ≤ 1 / 8
  msymm : Sym m
  modd : OddS m
  mdiag : Phi 1 1 m = X
  esymm : Sym e
  eeven : EvenS e
  ediag : Phi 1 1 e = 1
  msmall : wn r (m - lin) ≤ ENNReal.ofReal (r * β)
  esmall : wn r (e - 1) ≤ ENNReal.ofReal β

/-- cos((j-k)b) as a complex number -/
noncomputable def cs (p : ℕ × ℕ) (b : ℝ) : ℂ := ((Real.cos (((p.1 : ℝ) - p.2) * b) : ℝ) : ℂ)
noncomputable def Xb (m : DS) (r b : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun N => (r : ℂ) ^ N * ∑ p ∈ antidiagonal (N + 1), cf m p * cs p b
noncomputable def Eb (e : DS) (r b : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun N => (r : ℂ) ^ N * ∑ p ∈ antidiagonal N, cf e p * cs p b
/-- Restriction to the torus. -/
noncomputable def Tor (r b : ℝ) (F : DS) : PowerSeries ℂ :=
  Phi (r * Complex.exp (b * Complex.I)) (r * Complex.exp (-(b * Complex.I))) F
theorem coeff_Tor (r b : ℝ) (F : DS) (N : ℕ) : PowerSeries.coeff N (Tor r b F) =
    (r : ℂ) ^ N * ∑ p ∈ antidiagonal N, cf F p *
      (Complex.exp (b * Complex.I) ^ p.1 * Complex.exp (-(b * Complex.I)) ^ p.2) := by
  simp only [Tor, Phi, coeff_mk, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← HasAntidiagonal.mem_antidiagonal.mp hp, mul_pow, mul_pow, pow_add]; ring
theorem nrm_split (f : PowerSeries ℂ) (h0 : PowerSeries.coeff 0 f = 0) :
    nrm f = ∑' N : ℕ, W (N + 1) * ‖PowerSeries.coeff (N + 1) f‖ₑ := by
  have := tsum_eq_zero_add' (M := ℝ≥0∞) (f := fun N : ℕ => W N * ‖PowerSeries.coeff N f‖ₑ) ENNReal.summable
  unfold nrm; rw [this, h0]; simp

variable {m e : DS} {r β : ℝ}

theorem Adapted.mdiag' (h : Adapted m e r β) (N : ℕ) : ∑ p ∈ antidiagonal N, cf m p = if N = 1 then 1 else 0 := by
  rw [← coeff_diag, h.mdiag, PowerSeries.coeff_X]
theorem Adapted.ediag' (h : Adapted m e r β) (N : ℕ) : ∑ p ∈ antidiagonal N, cf e p = if N = 0 then 1 else 0 := by
  rw [← coeff_diag, h.ediag, PowerSeries.coeff_one]
theorem Adapted.mord (h : Adapted m e r β) : Ord 1 m := fun p hp => h.modd p (by rw [show p.1 + p.2 = 0 by omega]; simp)
theorem cf_lin (p : ℕ × ℕ) : cf lin p = if p.1 + p.2 = 1 then 1 / 2 else 0 := by
  have hz := cf_Xpow 1 p
  have hw := cf_wpow 1 p
  rw [pow_one] at hz hw
  rw [lin, cf_K_mul, cf_add, hz, hw]
  rcases p with ⟨j, k⟩
  simp only [Prod.mk.injEq]
  by_cases h : j + k = 1
  · rcases (show j = 1 ∧ k = 0 ∨ j = 0 ∧ k = 1 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rw [if_neg (by omega), if_neg (by omega), if_neg h]; simp
theorem Adapted.m_sub (h : Adapted m e r β) : Ord 3 (m - lin) := fun p hp => by
  rw [cf_sub, cf_lin]
  split_ifs with h1
  · have d := h.mdiag' 1
    have s := h.msymm (1, 0)
    rw [show antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} from rfl, sum_pair (by decide), if_pos rfl] at d
    simp only [Prod.swap] at s
    have e : cf m (1, 0) = 1 / 2 := by rw [s] at d; linear_combination d / 2
    rcases p with ⟨j, k⟩
    rcases (show j = 1 ∧ k = 0 ∨ j = 0 ∧ k = 1 by simp only at h1; omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [e, sub_self]
    · rw [s, e, sub_self]
  · rw [h.modd p (by rcases (show p.1 + p.2 = 0 ∨ p.1 + p.2 = 2 by omega) with q | q <;> rw [q] <;> decide), sub_zero]
theorem Adapted.e_sub (h : Adapted m e r β) : Ord 2 (e - 1) := fun p hp => by
  rw [cf_sub, cf_one]
  split_ifs with h1
  · have d := h.ediag' 0
    rw [h1]; simpa [sub_eq_zero] using d
  · have : p.1 + p.2 ≠ 0 := fun q => h1 (Prod.ext (by simp only; omega) (by simp only; omega))
    rw [h.eeven p (by rw [show p.1 + p.2 = 1 by omega]; decide), sub_zero]
/-- The hypotheses hold on every smaller radius. -/
theorem Adapted.mono (h : Adapted m e r β) {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) : Adapted m e s β := by
  have hr := h.rpos
  have hb := h.b0
  have q0 : 0 ≤ s / r := by positivity
  have q1 : s / r ≤ 1 := (div_le_one hr).mpr hsr
  refine ⟨hs, h.b0, h.b8, h.msymm, h.modd, h.mdiag, h.esymm, h.eeven, h.ediag, ?_, (wn_mono hsr _).trans h.esmall⟩
  refine (wn_low h.m_sub hs.le hsr hr).trans ((mul_le_mul' le_rfl h.msmall).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ (s / r) ^ 1 * (r * β) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one q0 q1 (by norm_num)) (by positivity)
    _ = _ := by field_simp

theorem Tor_z (h : Adapted m e r β) (b : ℝ) : Tor r b m = PowerSeries.X * (PowerSeries.C (r : ℂ) * Xb m r b) := by
  ext N
  rcases N with _ | N
  · rw [coeff_Tor]; simp [h.modd (0, 0) (by simp)]
  · rw [coeff_Tor, symm_sum _ h.msymm, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    simp only [Xb, coeff_mk, cs]; rw [pow_succ]; ring
theorem Tor_e (h : Adapted m e r β) (b : ℝ) : Tor r b e = Eb e r b := by
  ext N; rw [coeff_Tor, symm_sum _ h.esymm]; simp only [Eb, coeff_mk, cs]

/-- One coefficient: the weight of ξ^N and the factor (1+M)²/2 are covered by (j+k+1)⁵/2. -/
theorem term_bound (F : DS) {M N : ℕ} (hNM : N ≤ M) (t s b : ℝ) (hr : 0 < r)
    (h0 : ∑ p ∈ antidiagonal M, cf F p = 0)
    (hc : ∀ p ∈ antidiagonal M, cf F p = 0 ∨ |Real.cos (((p.1 : ℝ) - p.2) * b) - t| ≤ (1 + (M : ℝ)) ^ 2 / 2 * s)
    (hs : 0 ≤ s) :
    W N * ‖(r : ℂ) ^ N * ∑ p ∈ antidiagonal M, cf F p * cs p b‖ₑ ≤ (∑ p ∈ antidiagonal M,
      ‖cf F p‖ₑ * ((p.1 + p.2 + 1 : ℕ) : ℝ≥0∞) ^ 5 * ENNReal.ofReal r ^ N) * ENNReal.ofReal (s / 2) := by
  have e1 : ∑ p ∈ antidiagonal M, cf F p * cs p b = ∑ p ∈ antidiagonal M, cf F p * (cs p b - t) := by
    simp only [mul_sub, sum_sub_distrib]; rw [← sum_mul, h0]; simp
  rw [e1, mul_sum, sum_mul]
  refine (mul_le_mul' (le_refl (W N)) (enorm_sum_le _ _)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rcases hc p hp with h | h
  · simp [h]
  · have hn : ‖cs p b - t‖ₑ ≤ ENNReal.ofReal ((1 + (M : ℝ)) ^ 2 / 2 * s) := by
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      unfold cs; rw [← Complex.ofReal_sub, Complex.norm_real]; exact h
    have hrn : ‖(r : ℂ) ^ N‖ₑ = ENNReal.ofReal r ^ N := by
      rw [enorm_pow, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have hw : W N * ENNReal.ofReal ((1 + (M : ℝ)) ^ 2 / 2 * s) ≤
        ((M + 1 : ℕ) : ℝ≥0∞) ^ 5 * ENNReal.ofReal (s / 2) := by
      rw [W, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
      calc _ ≤ (1 + (M : ℝ)) ^ 3 * ((1 + (M : ℝ)) ^ 2 / 2 * s) := by gcongr
        _ = _ := by push_cast; ring
    rw [enorm_mul, enorm_mul, hrn, HasAntidiagonal.mem_antidiagonal.mp hp]
    calc _ ≤ W N * (ENNReal.ofReal r ^ N * (‖cf F p‖ₑ * ENNReal.ofReal ((1 + (M : ℝ)) ^ 2 / 2 * s))) := by gcongr
      _ = ‖cf F p‖ₑ * ENNReal.ofReal r ^ N * (W N * ENNReal.ofReal ((1 + (M : ℝ)) ^ 2 / 2 * s)) := by ring
      _ ≤ ‖cf F p‖ₑ * ENNReal.ofReal r ^ N * (((M + 1 : ℕ) : ℝ≥0∞) ^ 5 * ENNReal.ofReal (s / 2)) := by gcongr
      _ = _ := by ring
theorem lin_cs (M : ℕ) (b : ℝ) :
    ∑ p ∈ antidiagonal M, cf lin p * cs p b = if M = 1 then ((Real.cos b : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · subst h
    rw [show antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} from rfl, sum_pair (by decide), cf_lin, cf_lin]
    simp [cs]; ring
  · exact sum_eq_zero fun p hp => by
      rw [cf_lin, HasAntidiagonal.mem_antidiagonal.mp hp, if_neg h, zero_mul]
theorem lin_sum (M : ℕ) : ∑ p ∈ antidiagonal M, cf lin p = if M = 1 then 1 else 0 := by
  have := lin_cs M 0
  simpa [cs] using this

/-- **Lemma 3.1.** The corrections to cos b and 1 vanish where |cos b| = 1. -/
theorem X_close (h : Adapted m e r β) (b : ℝ) :
    nrm (Xb m r b - PowerSeries.C ((Real.cos b : ℝ) : ℂ)) ≤ ENNReal.ofReal (β / 2 * Real.sin b ^ 2) := by
  have hr := h.rpos
  have cc : ∀ N, PowerSeries.coeff N (Xb m r b - PowerSeries.C ((Real.cos b : ℝ) : ℂ)) =
      (r : ℂ) ^ N * ∑ p ∈ antidiagonal (N + 1), cf (m - lin) p * cs p b := fun N => by
    simp only [cf_sub, sub_mul, sum_sub_distrib, lin_cs, Xb, map_sub, coeff_mk, PowerSeries.coeff_C, mul_sub]
    rcases N with _ | N <;> simp
  have key : nrm (Xb m r b - PowerSeries.C ((Real.cos b : ℝ) : ℂ)) ≤
      ENNReal.ofReal r⁻¹ * wn r (m - lin) * ENNReal.ofReal (Real.sin b ^ 2 / 2) := by
    refine le_trans ?_ (mul_le_mul' (mul_le_mul' le_rfl (anti_le 1 _)) le_rfl)
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun N => ?_
    rw [cc]
    refine (term_bound (m - lin) N.le_succ (Real.cos b) (Real.sin b ^ 2) b hr ?_ ?_ (sq_nonneg _)).trans ?_
    · simp only [cf_sub, sum_sub_distrib]; rw [h.mdiag', lin_sum, sub_self]
    · intro p hp
      have hp' := HasAntidiagonal.mem_antidiagonal.mp hp
      rcases Nat.even_or_odd (p.1 + p.2) with hh | hh
      · left; rw [cf_sub, h.modd p hh, cf_lin, if_neg (by intro q; rw [q] at hh; exact absurd hh (by decide)), sub_zero]
      · right; rw [← hp']; exact cos_odd p.1 p.2 hh b
    · have hr1 : ENNReal.ofReal r⁻¹ * ENNReal.ofReal r = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]
      refine mul_le_mul' (le_of_eq ?_) le_rfl
      rw [mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [HasAntidiagonal.mem_antidiagonal.mp hp, pow_succ (ENNReal.ofReal r)]
      calc _ = (ENNReal.ofReal r⁻¹ * ENNReal.ofReal r) *
            (‖cf (m - lin) p‖ₑ * ((N + 1 + 1 : ℕ) : ℝ≥0∞) ^ 5 * ENNReal.ofReal r ^ N) := by rw [hr1, one_mul]
        _ = _ := by ring
  refine key.trans ((mul_le_mul' (mul_le_mul' le_rfl h.msmall) le_rfl).trans (le_of_eq ?_))
  have := h.b0
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp
theorem E_close (h : Adapted m e r β) (b : ℝ) :
    nrm (Eb e r b - 1) ≤ ENNReal.ofReal (β / 2 * Real.sin b ^ 2) := by
  have cc : ∀ N, PowerSeries.coeff N (Eb e r b - 1) =
      (r : ℂ) ^ N * ∑ p ∈ antidiagonal N, cf (e - 1) p * cs p b := fun N => by
    have o : ∑ p ∈ antidiagonal N, cf 1 p * cs p b = if N = 0 then 1 else 0 := by
      split_ifs with h0
      · subst h0; simp [cf_one, cs]
      · exact sum_eq_zero fun p hp => by
          rw [cf_one, if_neg (by rintro rfl; exact h0 (HasAntidiagonal.mem_antidiagonal.mp hp).symm), zero_mul]
    simp only [cf_sub, sub_mul, sum_sub_distrib, o, Eb, map_sub, coeff_mk, PowerSeries.coeff_one, mul_sub]
    rcases N with _ | N <;> simp
  have key : nrm (Eb e r b - 1) ≤ wn r (e - 1) * ENNReal.ofReal (Real.sin b ^ 2 / 2) := by
    refine le_trans ?_ (mul_le_mul' (anti_le 0 _) le_rfl)
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun N => ?_
    rw [cc]
    refine (term_bound (e - 1) le_rfl 1 (Real.sin b ^ 2) b h.rpos ?_ ?_ (sq_nonneg _)).trans ?_
    · rw [← coeff_diag]
      have d := h.ediag' N
      have d1 : ∑ p ∈ antidiagonal N, cf 1 p = if N = 0 then 1 else 0 := by
        rw [← coeff_diag, Phi_one, PowerSeries.coeff_one]
      rw [coeff_diag]; simp only [cf_sub, sum_sub_distrib]; rw [d, d1, sub_self]
    · intro p hp
      have hp' := HasAntidiagonal.mem_antidiagonal.mp hp
      rcases Nat.even_or_odd (p.1 + p.2) with hh | hh
      · right; rw [← hp']; exact cos_even p.1 p.2 hh b
      · left; rw [cf_sub, h.eeven p hh, cf_one, if_neg (by rintro rfl; exact absurd hh (by decide)), sub_zero]
    · refine mul_le_mul' (le_of_eq (sum_congr rfl fun p hp => ?_)) le_rfl
      rw [HasAntidiagonal.mem_antidiagonal.mp hp]; rfl
  refine key.trans ((mul_le_mul' h.esmall le_rfl).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_mul h.b0]; congr 1; ring
theorem X_le (h : Adapted m e r β) (b : ℝ) :
    nrm (Xb m r b) ≤ ENNReal.ofReal (|Real.cos b| + Real.sin b ^ 2 / 16) := by
  have := nrm_add (PowerSeries.C ((Real.cos b : ℝ) : ℂ)) (Xb m r b - PowerSeries.C ((Real.cos b : ℝ) : ℂ))
  rw [add_sub_cancel, nrm_C, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs] at this
  have b0 := h.b0
  refine (this.trans (add_le_add le_rfl (X_close h b))).trans ?_
  rw [← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [mul_le_mul_of_nonneg_right h.b8 (sq_nonneg (Real.sin b))]
theorem X_one (h : Adapted m e r β) (b : ℝ) : nrm (Xb m r b) ≤ 1 := by
  refine (X_le h b).trans (ENNReal.ofReal_le_one.mpr ?_)
  linarith [abs_cos_le b, sq_nonneg (Real.sin b)]
theorem X_half (h : Adapted m e r β) {b : ℝ} (hb : |b| ≤ Real.pi / 2) :
    nrm (Xb m r b) ≤ ENNReal.ofReal (Real.cos (b / 2)) := by
  have ⟨h1, h2⟩ := abs_le.mp hb
  refine (X_le h b).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h2⟩), Real.sin_sq]
  have c0 : 0 ≤ Real.cos (b / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have c1 := Real.cos_le_one (b / 2)
  have e : Real.cos b = 2 * Real.cos (b / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
  rw [e]
  generalize Real.cos (b / 2) = c at *
  have a1 : c ^ 2 ≤ 1 := by nlinarith
  have a2 : c ^ 2 * (1 + c) ≤ 1 + c := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr a2), mul_nonneg (sub_nonneg.mpr c1) c0]

end Treschev
