import Treschev.Tori
import Treschev.Arc
set_option linter.deprecated false

/-! Powers of m do not grow: substitution of m costs a power of the degree, but no part of the radius. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

variable {m e : DS} {r β : ℝ}

/-- One coefficient of F from its restrictions to the tori. -/
theorem coef_Tor (F : DS) (p : ℕ × ℕ) :
    ∫ b in (-(Real.pi / 2))..(Real.pi / 2), PowerSeries.coeff (p.1 + p.2) (Tor r b F) *
      Complex.exp ((((p.2 : ℤ) - p.1 : ℤ) : ℂ) * Complex.I * b) = Real.pi * ((r : ℂ) ^ (p.1 + p.2) * cf F p) := by
  have e : ∀ b : ℝ, PowerSeries.coeff (p.1 + p.2) (Tor r b F) *
      Complex.exp ((((p.2 : ℤ) - p.1 : ℤ) : ℂ) * Complex.I * b) = ∑ q ∈ antidiagonal (p.1 + p.2),
        ((r : ℂ) ^ (p.1 + p.2) * cf F q) * Complex.exp (((2 * ((q.1 : ℤ) - p.1) : ℤ) : ℂ) * Complex.I * b) := fun b => by
    rw [coeff_Tor, mul_sum, sum_mul]
    refine sum_congr rfl fun q hq => ?_
    have hq' := HasAntidiagonal.mem_antidiagonal.mp hq
    have x : Complex.exp (((2 * ((q.1 : ℤ) - p.1) : ℤ) : ℂ) * Complex.I * b) =
        Complex.exp ((((q.1 : ℤ) - q.2 : ℤ) : ℂ) * Complex.I * b) * Complex.exp ((((p.2 : ℤ) - p.1 : ℤ) : ℂ) * Complex.I * b) := by
      rw [← Complex.exp_add, show (2 * ((q.1 : ℤ) - p.1) : ℤ) = ((q.1 : ℤ) - q.2) + ((p.2 : ℤ) - p.1) by omega]
      congr 1; push_cast; ring
    rw [mono_exp, x]; ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum (fun q _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
  rw [sum_eq_single p]
  · simp only [sub_self, mul_zero, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one,
      intervalIntegral.integral_const, Complex.real_smul]
    push_cast; ring
  · intro q hq hne
    have hq' := HasAntidiagonal.mem_antidiagonal.mp hq
    rw [intervalIntegral.integral_const_mul,
      int_exp _ (by intro h; apply hne; ext <;> omega), mul_zero]
  · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr rfl) h

/-- The coefficients of m^i. -/
theorem pow_coef (h : Adapted m e r β) (i : ℕ) (p : ℕ × ℕ) :
    ‖cf (m ^ i) p‖ * r ^ (p.1 + p.2) * (1 + ((p.1 + p.2 - i : ℕ) : ℝ)) ^ 3 ≤ r ^ i := by
  have r0 := h.rpos
  rcases Nat.lt_or_ge (p.1 + p.2) i with hi | hi
  · rw [h.mord.pow i p hi]; simp; positivity
  have w0 : (0 : ℝ) < (1 + ((p.1 + p.2 - i : ℕ) : ℝ)) ^ 3 := by positivity
  have t : ∀ b : ℝ, ‖PowerSeries.coeff (p.1 + p.2) (Tor r b (m ^ i))‖ ≤
      r ^ i / (1 + ((p.1 + p.2 - i : ℕ) : ℝ)) ^ 3 := fun b => by
    have a := Tor_z h b
    unfold Tor at a ⊢
    have x : W (p.1 + p.2 - i) * ‖PowerSeries.coeff (p.1 + p.2 - i) (Xb m r b ^ i)‖ₑ ≤ 1 := by
      have := nrm_pow_le _ 1 (X_one h b) i
      rw [one_pow] at this
      exact (ENNReal.le_tsum (p.1 + p.2 - i)).trans this
    rw [W, ← ofReal_norm, ← ENNReal.ofReal_mul w0.le, ENNReal.ofReal_le_one] at x
    rw [Phi_pow, a, mul_pow, mul_pow, PowerSeries.coeff_X_pow_mul', if_pos hi, ← map_pow, PowerSeries.coeff_C_mul,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r0.le, le_div_iff₀ w0]
    calc _ = r ^ i * ((1 + ((p.1 + p.2 - i : ℕ) : ℝ)) ^ 3 * ‖PowerSeries.coeff (p.1 + p.2 - i) (Xb m r b ^ i)‖) := by ring
      _ ≤ r ^ i * 1 := by gcongr
      _ = _ := mul_one _
  have q := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (C := r ^ i / (1 + ((p.1 + p.2 - i : ℕ) : ℝ)) ^ 3)
    (f := fun b : ℝ => PowerSeries.coeff (p.1 + p.2) (Tor r b (m ^ i)) *
      Complex.exp ((((p.2 : ℤ) - p.1 : ℤ) : ℂ) * Complex.I * b)) (fun b _ => by
      have : ‖Complex.exp ((((p.2 : ℤ) - p.1 : ℤ) : ℂ) * Complex.I * b)‖ = 1 := by
        rw [show (((p.2 : ℤ) - p.1 : ℤ) : ℂ) * Complex.I * b = (((((p.2 : ℤ) - p.1 : ℤ) : ℝ) * b : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, this, mul_one]; exact t b)
  rw [coef_Tor, show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring, abs_of_pos Real.pi_pos, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_pow, Complex.norm_real, Real.norm_of_nonneg r0.le,
    mul_comm _ Real.pi] at q
  have := le_of_mul_le_mul_left q Real.pi_pos
  rw [le_div_iff₀ w0] at this
  rwa [mul_comm ‖cf (m ^ i) p‖]

theorem sum_sq : ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) ≤ ENNReal.ofReal 2 := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr hasSum_zeta_two
  simp only [range_one, sum_singleton, Nat.cast_zero, Nat.cast_add, Nat.cast_one] at h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable, h.tsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Real.pi_lt_d2
  have := Real.pi_pos
  norm_num; nlinarith

/-- **Lemma 3.2 (a).** -/
theorem pow_nm (h : Adapted m e r β) (i : ℕ) : nm r (m ^ i) ≤ ENNReal.ofReal (2 * ((i : ℝ) + 1) * r ^ i) := by
  have r0 := h.rpos
  have h4 : nm r (m ^ i) = ∑' N, ∑ p ∈ antidiagonal N, ‖cf (m ^ i) p‖ₑ * ENNReal.ofReal r ^ (p.1 + p.2) := by
    unfold nm
    rw [← (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq]
    refine (ENNReal.tsum_sigma (β := fun N : ℕ => {x // x ∈ antidiagonal N})
      (fun (_ : ℕ) p => ‖cf (m ^ i) p.1‖ₑ * ENNReal.ofReal r ^ (p.1.1 + p.1.2))).trans ?_
    refine tsum_congr fun N => ?_
    rw [tsum_fintype]
    exact Finset.sum_coe_sort (antidiagonal N) (fun p => ‖cf (m ^ i) p‖ₑ * ENNReal.ofReal r ^ (p.1 + p.2))
  have low : ∑ N ∈ range i, ∑ p ∈ antidiagonal N, ‖cf (m ^ i) p‖ₑ * ENNReal.ofReal r ^ (p.1 + p.2) = 0 :=
    sum_eq_zero fun N hN => sum_eq_zero fun p hp => by
      rw [h.mord.pow i p (by rw [HasAntidiagonal.mem_antidiagonal.mp hp]; exact mem_range.mp hN)]; simp
  rw [h4, ← ENNReal.summable.sum_add_tsum_nat_add' (k := i), low, zero_add]
  calc _ ≤ ∑' n : ℕ, ENNReal.ofReal (((i : ℝ) + 1) * r ^ i) * ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        have b : ∀ p ∈ antidiagonal (n + i), ‖cf (m ^ i) p‖ₑ * ENNReal.ofReal r ^ (p.1 + p.2) ≤
            ENNReal.ofReal (r ^ i / (1 + (n : ℝ)) ^ 3) := fun p hp => by
          have c := pow_coef h i p
          rw [← ofReal_norm, ← ENNReal.ofReal_pow r0.le, ← ENNReal.ofReal_mul (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [HasAntidiagonal.mem_antidiagonal.mp hp, Nat.add_sub_cancel] at c
          rw [HasAntidiagonal.mem_antidiagonal.mp hp, le_div_iff₀ (by positivity)]; exact c
        refine (sum_le_card_nsmul _ _ _ b).trans ?_
        rw [Finset.Nat.card_antidiagonal, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : ((n + i + 1 : ℕ) : ℝ) ≤ ((i : ℝ) + 1) * (1 + n) := by
          push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) n)]
        calc _ ≤ ((i : ℝ) + 1) * (1 + n) * (r ^ i / (1 + (n : ℝ)) ^ 3) := by gcongr
          _ = _ := by rw [add_comm (n : ℝ) 1]; field_simp
    _ ≤ ENNReal.ofReal (((i : ℝ) + 1) * r ^ i) * ENNReal.ofReal 2 := by
        rw [ENNReal.tsum_mul_left]; exact mul_le_mul' le_rfl sum_sq
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

theorem nm_sum (s : Finset ℕ) (F : ℕ → DS) : nm r (∑ k ∈ s, F k) ≤ ∑ k ∈ s, nm r (F k) := by
  induction s using Finset.cons_induction with
  | empty => simp [nm]
  | cons a s ha ih => rw [sum_cons, sum_cons]; exact (nm_add r _ _).trans (add_le_add le_rfl ih)

/-- The Taylor remainder of one power. -/
theorem pow_rem (h : Adapted m e r β) {ϱ y : ℝ} (hϱ : 0 < ϱ) (hy : 0 ≤ y) (hr : ϱ + y ≤ r) {η : DS}
    (nη : nm ϱ η ≤ ENNReal.ofReal y) (n i : ℕ) :
    nm ϱ ((m + η) ^ i - ∑ k ∈ range n, K (i.choose k : ℂ) * m ^ (i - k) * η ^ k) ≤
      ENNReal.ofReal (2 * y ^ n * ((i : ℝ) + 1) * (i.choose n : ℝ) * r ^ (i - n)) := by
  have hm := h.mono hϱ (by linarith)
  have np : ∀ k, nm ϱ (η ^ k) ≤ ENNReal.ofReal (y ^ k) := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, ← K_one, nm_K]; simp
    | succ k ih => rw [pow_succ, pow_succ]; exact bmul ih nη (by positivity)
  have e : ∀ D, i < D → (m + η) ^ i = ∑ k ∈ range D, K (i.choose k : ℂ) * m ^ (i - k) * η ^ k := fun D hD => by
    rw [add_comm, add_pow]
    refine (sum_congr rfl fun k _ => ?_).trans (sum_subset (range_subset_range.mpr hD) fun k _ hk => ?_)
    · rw [show ((i.choose k : ℕ) : DS) = K (i.choose k : ℂ) by simp [K]]; ring
    · rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]; simp [K]
  rcases Nat.lt_or_ge i n with hi | hi
  · rw [e n hi, sub_self]; simp [nm]
  rw [e (n + (i - n + 1)) (by omega), sum_range_add, add_sub_cancel_left]
  have b : ∀ l ∈ range (i - n + 1), nm ϱ (K (i.choose (n + l) : ℂ) * m ^ (i - (n + l)) * η ^ (n + l)) ≤
      ENNReal.ofReal (2 * y ^ n * ((i : ℝ) + 1) * (i.choose n : ℝ) * (y ^ l * ϱ ^ (i - n - l) * ((i - n).choose l : ℝ))) :=
    fun l hl => by
      have hl' : l ≤ i - n := by have := mem_range.mp hl; omega
      refine (bmul (bK (x := (i.choose (n + l) : ℝ)) (by simp) (pow_nm hm (i - (n + l))) (by positivity)) (np _)
        (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      have c : (i.choose (n + l) : ℝ) ≤ i.choose n * (i - n).choose l := by
        have := Nat.choose_mul (n := i) (Nat.le_add_right n l)
        rw [Nat.add_sub_cancel_left] at this
        exact_mod_cast (Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.le_add_right n l))).trans this.le
      have d : ((i - (n + l) : ℕ) : ℝ) ≤ i := by exact_mod_cast Nat.sub_le _ _
      calc _ ≤ (i.choose n * (i - n).choose l : ℝ) * (2 * ((i : ℝ) + 1) * ϱ ^ (i - (n + l))) * y ^ (n + l) := by gcongr
        _ = _ := by rw [Nat.sub_sub, pow_add]; ring
  refine (nm_sum _ _).trans ((sum_le_sum b).trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => by positivity), ← mul_sum, ← add_pow]
  refine ENNReal.ofReal_le_ofReal ?_
  gcongr; linarith

/-- Taylor terms, summed over the powers. -/
theorem tay_ord {G μ : DS} (hG : Ord 1 G) (hμ : Ord 1 μ) (g : PowerSeries ℂ) (k D : ℕ) :
    Ord D (tay g G μ k - ∑ i ∈ range D, K (coeff i g) * (K (i.choose k : ℂ) * G ^ (i - k) * μ ^ k)) := by
  rcases Nat.lt_or_ge k D with hk | hk
  · have a := tay_part hG hμ g k D hk
    have z : ∑ i ∈ range k, K (coeff i g) * (K (i.choose k : ℂ) * G ^ (i - k) * μ ^ k) = 0 := sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]; simp [K]
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk.le
    rw [Nat.add_sub_cancel_left] at a
    rw [sum_range_add, z, zero_add]
    convert a using 3 with i
    rw [Nat.add_sub_cancel_left, add_comm k, ← K_mul]; ring
  · rw [sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp hi; omega)]; simp [K], sub_zero]
    exact ((hμ.pow k).mono hk).mull _

/-- **Lemma 3.2 (b).** The Taylor formula for g(m+η), where ϱ + y ≤ r. -/
theorem taylor_nm (h : Adapted m e r β) {ϱ y : ℝ} (hϱ : 0 < ϱ) (hy : 0 ≤ y) (hr : ϱ + y ≤ r) {η : DS} (oη : Ord 1 η)
    (nη : nm ϱ η ≤ ENNReal.ofReal y) (g : PowerSeries ℂ) (n : ℕ) :
    nm ϱ (comp g (m + η) - ∑ k ∈ range n, tay g m η k) ≤
      ∑' i, ‖coeff i g‖ₑ * ENNReal.ofReal (2 * y ^ n * ((i : ℝ) + 1) * (i.choose n : ℝ) * r ^ (i - n)) := by
  refine (ser_bound ϱ _ (fun i => K (coeff i g) *
    ((m + η) ^ i - ∑ k ∈ range n, K (i.choose k : ℂ) * m ^ (i - k) * η ^ k)) fun D => ?_).trans
    (ENNReal.tsum_le_tsum fun i => ?_)
  · have a := (comp_part (h.mord.add oη) g D).sub (Ord.sum (range n) _ fun k _ => tay_ord h.mord oη g k D)
    rw [sum_sub_distrib, sum_comm] at a
    convert a using 1
    simp only [part, mul_sub, sum_sub_distrib, mul_sum]; ring
  · rw [nm_K_mul]; exact mul_le_mul' le_rfl (pow_rem h hϱ hy hr nη n i)
theorem comp_nm (h : Adapted m e r β) (g : PowerSeries ℂ) :
    nm r (comp g m) ≤ ∑' i, ‖coeff i g‖ₑ * ENNReal.ofReal (2 * ((i : ℝ) + 1) * r ^ i) :=
  (comp_norm h.mord r g).trans (ENNReal.tsum_le_tsum fun i => mul_le_mul' le_rfl (pow_nm h i))

end Treschev
