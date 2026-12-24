import Mathlib
/-! # n dimensions: the weight of the ball and relative entropy -/
open Finset Real
namespace Treschev.N
variable {ι : Type*} [Fintype ι]

/-- total degree -/
def deg (K : ι →₀ ℕ) : ℕ := ∑ i, K i
/-- q^K -/
noncomputable def qp (q : ι → ℝ) (K : ι →₀ ℕ) : ℝ := ∏ i, q i ^ K i
/-- the point of the simplex where r ↦ r^t is maximal -/
noncomputable def dir (t : ι →₀ ℕ) (i : ι) : ℝ := (t i : ℝ) / deg t
/-- w(t) = ∏ (t_i/|t|)^{t_i} -/
noncomputable def w (t : ι →₀ ℕ) : ℝ := qp (dir t) t

theorem deg_add (s t : ι →₀ ℕ) : deg (s + t) = deg s + deg t := by simp [deg, sum_add_distrib]
theorem le_deg (t : ι →₀ ℕ) (i : ι) : t i ≤ deg t := single_le_sum (f := fun i => t i) (fun _ _ => Nat.zero_le _) (mem_univ i)
theorem deg_eq_zero {t : ι →₀ ℕ} (h : deg t = 0) : t = 0 := by
  ext i; have := le_deg t i; simp; omega
@[simp] theorem deg_zero : deg (0 : ι →₀ ℕ) = 0 := by simp [deg]
theorem dir_nonneg (t : ι →₀ ℕ) (i : ι) : 0 ≤ dir t i := by unfold dir; positivity
theorem dir_sum (t : ι →₀ ℕ) : ∑ i, dir t i ≤ 1 := by
  unfold dir; rw [← sum_div, ← Nat.cast_sum]; exact div_self_le_one _
theorem qp_nonneg {q : ι → ℝ} (h : ∀ i, 0 ≤ q i) (K : ι →₀ ℕ) : 0 ≤ qp q K := prod_nonneg fun i _ => pow_nonneg (h i) _
theorem qp_add (q : ι → ℝ) (s t : ι →₀ ℕ) : qp q (s + t) = qp q s * qp q t := by
  simp [qp, pow_add, prod_mul_distrib]
theorem w_pos (t : ι →₀ ℕ) : 0 < w t := by
  refine prod_pos fun i _ => ?_
  rcases Nat.eq_zero_or_pos (t i) with h | h
  · simp [h]
  · have : 0 < deg t := lt_of_lt_of_le h (le_deg t i)
    unfold dir; positivity
theorem w_add (s K : ι →₀ ℕ) : w (s + K) = qp (dir (s + K)) s * qp (dir (s + K)) K := qp_add _ _ _

/-- elementary inequality behind Hellinger ≤ KL -/
theorem log_hell {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p * (log q - log p) ≤ -(√p - √q) ^ 2 + q - p := by
  have a := sq_sqrt hp.le
  have b := sq_sqrt hq.le
  have sp := sqrt_pos.mpr hp
  have sq := sqrt_pos.mpr hq
  have h := log_le_sub_one_of_pos (div_pos sq sp)
  rw [log_div sq.ne' sp.ne', log_sqrt hq.le, log_sqrt hp.le] at h
  have : p * (√q / √p) = √p * √q := by rw [← mul_div_assoc, div_eq_iff sp.ne']; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h hp.le]

/-- q^s ≤ w(s) exp(-V), with V controlling |s| q_i - 2 s_i. -/
theorem entropy (s : ι →₀ ℕ) (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i ≤ 1) :
    ∃ V : ℝ, 0 ≤ V ∧ qp q s ≤ w s * exp (-V) ∧ ∀ i, (deg s : ℝ) * q i ≤ 2 * s i + 12 * V := by
  classical
  refine ⟨deg s * ∑ i, (√(dir s i) - √(q i)) ^ 2, by positivity, ?_, fun i => ?_⟩
  · rcases Nat.eq_zero_or_pos (deg s) with h0 | h0
    · obtain rfl := deg_eq_zero h0; simp [qp, w]
    by_cases hz : ∃ i, 0 < s i ∧ q i = 0
    · obtain ⟨i, a, b⟩ := hz
      have : qp q s = 0 := prod_eq_zero (mem_univ i) (by rw [b, zero_pow a.ne'])
      rw [this]; exact mul_nonneg (w_pos s).le (exp_pos _).le
    push Not at hz
    have dpos : (0 : ℝ) < deg s := by exact_mod_cast h0
    have key : ∀ i, q i ^ s i ≤ dir s i ^ s i * exp (deg s * (-(√(dir s i) - √(q i)) ^ 2 + q i - dir s i)) := fun i => by
      rcases Nat.eq_zero_or_pos (s i) with h | h
      · have : dir s i = 0 := by simp [dir, h]
        rw [this, h]; simp [sq_sqrt (hq i)]
      · have qpos : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm (hz i h))
        have ppos : 0 < dir s i := by unfold dir; positivity
        have e : (s i : ℝ) = deg s * dir s i := by unfold dir; field_simp
        rw [← exp_log (pow_pos qpos (s i)), ← exp_log (pow_pos ppos (s i)), ← exp_add, exp_le_exp, log_pow, log_pow]
        have := mul_le_mul_of_nonneg_left (log_hell ppos qpos) dpos.le
        rw [e]; nlinarith
    refine (Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hq i) _) fun i _ => key i).trans ?_
    rw [prod_mul_distrib, ← exp_sum]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (w_pos s).le
    have d1 : ∑ i, dir s i = 1 := by unfold dir; rw [← sum_div, ← Nat.cast_sum]; exact div_self dpos.ne'
    rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_neg_distrib, d1]
    nlinarith
  · have m : (√(dir s i) - √(q i)) ^ 2 ≤ ∑ i, (√(dir s i) - √(q i)) ^ 2 :=
      single_le_sum (f := fun i => (√(dir s i) - √(q i)) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have a := sq_sqrt (hq i)
    have b := sq_sqrt (dir_nonneg s i)
    have t : q i ≤ 2 * dir s i + 12 * (√(dir s i) - √(q i)) ^ 2 := by
      nlinarith [sq_nonneg (14 * √(dir s i) - 12 * √(q i))]
    have e : (deg s : ℝ) * dir s i = s i := by
      rcases Nat.eq_zero_or_pos (deg s) with h | h
      · obtain rfl := deg_eq_zero h; simp
      · unfold dir; field_simp
    have dn : (0 : ℝ) ≤ deg s := by positivity
    calc _ ≤ (deg s : ℝ) * (2 * dir s i + 12 * ∑ i, (√(dir s i) - √(q i)) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) dn
      _ = _ := by rw [mul_add, ← e]; ring

theorem qp_le_w (s : ι →₀ ℕ) (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i ≤ 1) : qp q s ≤ w s := by
  obtain ⟨V, a, b, -⟩ := entropy s q hq h1
  exact b.trans (mul_le_of_le_one_right (w_pos s).le (exp_le_one_iff.mpr (by linarith)))

/-- (1+1/m)^m ≤ e in the form used below -/
theorem pow_succ_le (m : ℕ) : ((m : ℝ) + 1) ^ m ≤ exp 1 * (m : ℝ) ^ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp; 
  have hm : (0 : ℝ) < m := by exact_mod_cast h
  have : ((m : ℝ) + 1) ^ m = (m : ℝ) ^ m * (1 / m + 1) ^ m := by rw [← mul_pow]; congr 1; field_simp; ring
  rw [this, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc _ ≤ exp (1 / m) ^ m := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
    _ = exp 1 := by rw [← exp_natCast_mul]; congr 1; field_simp

variable [DecidableEq ι]
/-- w written without quotients -/
theorem w_mul (t : ι →₀ ℕ) : w t * (deg t : ℝ) ^ deg t = ∏ i, (t i : ℝ) ^ t i := by
  rcases Nat.eq_zero_or_pos (deg t) with h | h
  · obtain rfl := deg_eq_zero h; simp [w, qp]
  · have : (deg t : ℝ) ≠ 0 := by positivity
    simp only [w, qp, dir, div_pow, prod_div_distrib]
    rw [prod_pow_eq_pow_sum]; exact div_mul_cancel₀ _ (pow_ne_zero _ this)

/-- removing one unit: (κ_i+1) w(κ) ≤ e (|κ|+1) w(κ+e_i) -/
theorem w_remove (κ : ι →₀ ℕ) (i : ι) :
    ((κ i : ℝ) + 1) * w κ ≤ exp 1 * (deg κ + 1) * w (κ + Finsupp.single i 1) := by
  have d : deg (κ + Finsupp.single i 1) = deg κ + 1 := by
    rw [deg_add]; congr 1; simp [deg, Finsupp.single_apply]
  have A := w_mul κ
  have B := w_mul (κ + Finsupp.single i 1)
  rw [d] at B
  have P : ((κ i : ℝ) + 1) * ∏ j, (κ j : ℝ) ^ κ j ≤ ∏ j, (((κ + Finsupp.single i 1 : ι →₀ ℕ) j : ℕ) : ℝ) ^ (κ + Finsupp.single i 1 : ι →₀ ℕ) j := by
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun j => (((κ + Finsupp.single i 1 : ι →₀ ℕ) j : ℕ) : ℝ) ^ (κ + Finsupp.single i 1 : ι →₀ ℕ) j) (mem_univ i)]
    have e : ∏ j ∈ univ.erase i, (((κ + Finsupp.single i 1 : ι →₀ ℕ) j : ℕ) : ℝ) ^ (κ + Finsupp.single i 1 : ι →₀ ℕ) j = ∏ j ∈ univ.erase i, (κ j : ℝ) ^ κ j :=
      prod_congr rfl fun j hj => by simp [Finsupp.single_apply, (ne_of_mem_erase hj).symm]
    rw [e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simp only [add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one, pow_succ]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  have M := pow_succ_le (deg κ)
  have pos : (0 : ℝ) < (deg κ + 1 : ℝ) ^ deg κ := by positivity
  have w1 := w_pos κ
  have w2 := w_pos (κ + Finsupp.single i 1)
  refine le_of_mul_le_mul_right ?_ pos
  calc ((κ i : ℝ) + 1) * w κ * (deg κ + 1 : ℝ) ^ deg κ ≤ ((κ i : ℝ) + 1) * w κ * (exp 1 * (deg κ : ℝ) ^ deg κ) :=
        mul_le_mul_of_nonneg_left M (by positivity)
    _ = exp 1 * (((κ i : ℝ) + 1) * ∏ j, (κ j : ℝ) ^ κ j) := by rw [← A]; ring
    _ ≤ exp 1 * (w (κ + Finsupp.single i 1) * ((deg κ + 1 : ℕ) : ℝ) ^ (deg κ + 1)) := by
        rw [B]; exact mul_le_mul_of_nonneg_left P (exp_pos _).le
    _ = _ := by push_cast; ring

section
variable (κ : ι →₀ ℕ) (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i ≤ 1)
include hq h1

theorem take_one (i : ι) : (κ i : ℝ) * qp q κ ≤ exp 1 * deg κ * w κ * q i := by
  rcases Nat.eq_zero_or_pos (κ i) with h | h
  · rw [h]; simp only [Nat.cast_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (by positivity) (w_pos κ).le) (hq i)
  obtain ⟨κ', rfl⟩ : ∃ κ' : ι →₀ ℕ, κ = κ' + Finsupp.single i 1 :=
    ⟨κ - Finsupp.single i 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)).symm⟩
  have d : deg (κ' + Finsupp.single i 1) = deg κ' + 1 := by
    rw [deg_add]; congr 1; simp [deg, Finsupp.single_apply]
  have s : qp q (Finsupp.single i 1) = q i := by
    unfold qp; rw [prod_eq_single i (fun j _ hj => by simp [Finsupp.single_apply, hj.symm]) (by simp)]; simp
  rw [qp_add, s, d]
  have a := w_remove κ' i
  have b := qp_le_w κ' q hq h1
  simp only [add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
  calc ((κ' i : ℝ) + 1) * (qp q κ' * q i) = (((κ' i : ℝ) + 1) * qp q κ') * q i := by ring
    _ ≤ (((κ' i : ℝ) + 1) * w κ') * q i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by positivity)) (hq i)
    _ ≤ _ := mul_le_mul_of_nonneg_right a (hq i)

theorem take_two (i j : ι) (hij : i ≠ j) :
    (κ i : ℝ) * κ j * qp q κ ≤ (exp 1 * deg κ) ^ 2 * w κ * (q i * q j) := by
  rcases Nat.eq_zero_or_pos (κ i) with h | h
  · rw [h]; simp only [Nat.cast_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (by positivity) (w_pos κ).le) (mul_nonneg (hq i) (hq j))
  obtain ⟨κ', rfl⟩ : ∃ κ' : ι →₀ ℕ, κ = κ' + Finsupp.single i 1 :=
    ⟨κ - Finsupp.single i 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)).symm⟩
  have d : deg (κ' + Finsupp.single i 1) = deg κ' + 1 := by
    rw [deg_add]; congr 1; simp [deg, Finsupp.single_apply]
  have s : qp q (Finsupp.single i 1) = q i := by
    unfold qp; rw [prod_eq_single i (fun j _ hj => by simp [Finsupp.single_apply, hj.symm]) (by simp)]; simp
  rw [qp_add, s, d]
  have a := w_remove κ' i
  have b := take_one κ' q hq h1 j
  have hz : (Finsupp.single i 1 : ι →₀ ℕ) j = 0 := by simp [Finsupp.single_apply, hij]
  simp only [add_apply, Finsupp.single_eq_same, hz, add_zero, Nat.cast_add, Nat.cast_one]
  have e := (exp_pos 1).le
  have w2 := (w_pos (κ' + Finsupp.single i 1)).le
  calc ((κ' i : ℝ) + 1) * κ' j * (qp q κ' * q i) = (((κ' i : ℝ) + 1) * q i) * (κ' j * qp q κ') := by ring
    _ ≤ (((κ' i : ℝ) + 1) * q i) * (exp 1 * deg κ' * w κ' * q j) :=
        mul_le_mul_of_nonneg_left b (mul_nonneg (by positivity) (hq i))
    _ = (exp 1 * deg κ' * (q i * q j)) * (((κ' i : ℝ) + 1) * w κ') := by ring
    _ ≤ (exp 1 * deg κ' * (q i * q j)) * (exp 1 * (deg κ' + 1) * w (κ' + Finsupp.single i 1)) :=
        mul_le_mul_of_nonneg_left a (mul_nonneg (by positivity) (mul_nonneg (hq i) (hq j)))
    _ ≤ (exp 1 * (deg κ' + 1) * (q i * q j)) * (exp 1 * (deg κ' + 1) * w (κ' + Finsupp.single i 1)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hq i) (hq j))) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) e
    _ = _ := by ring
end
end Treschev.N
