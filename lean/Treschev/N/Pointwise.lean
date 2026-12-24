import Treschev.N.Weight
import Treschev.N.Major
/-! # n dimensions: the bound on a single torus -/
open Finset Real
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def dt (κ : ι →₀ ℕ) (σ : ι → ℝ) : ℝ := ∑ i, (κ i : ℝ) * σ i
theorem dt_nonneg (κ : ι →₀ ℕ) {σ : ι → ℝ} (h : ∀ i, 0 ≤ σ i) : 0 ≤ dt κ σ :=
  sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (h i)
theorem dt_le (κ : ι →₀ ℕ) {σ : ι → ℝ} (h : ∀ i, σ i ≤ 1) : dt κ σ ≤ deg κ := by
  unfold dt deg; push_cast
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (Nat.cast_nonneg _) (h i)

omit [DecidableEq ι] in
theorem pair_sum (A : ι → ℝ) : ∑ i, ∑ j, (A i + A j) / 2 = Fintype.card ι * ∑ i, A i := by
  simp only [← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]; ring

section
variable (κ : ι →₀ ℕ) (q σ : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i ≤ 1) (h0 : ∀ i, 0 ≤ σ i) (hs : ∀ i, σ i ≤ 1)
include hq h1 h0

theorem quad_pair (i j : ι) : (κ i * σ i) * (κ j * σ j) * qp q κ ≤
    (exp 1 * deg κ) ^ 2 * w κ * ((q i * σ i ^ 2 + q j * σ j ^ 2) / 2) := by
  have w0 := (w_pos κ).le
  have e1 : (1 : ℝ) ≤ exp 1 := one_le_exp (by norm_num)
  have qi1 : ∀ i, q i ≤ 1 := fun i => (single_le_sum (fun j _ => hq j) (mem_univ i)).trans h1
  by_cases h : i = j
  · subst h
    have a := take_one κ q hq h1 i
    have b : (κ i : ℝ) ≤ exp 1 * deg κ := by
      have : (κ i : ℝ) ≤ deg κ := by exact_mod_cast le_deg κ i
      nlinarith [Nat.cast_nonneg (α := ℝ) (deg κ)]
    calc _ = (σ i ^ 2 * κ i) * (κ i * qp q κ) := by ring
      _ ≤ (σ i ^ 2 * κ i) * (exp 1 * deg κ * w κ * q i) := mul_le_mul_of_nonneg_left a (by positivity)
      _ ≤ (σ i ^ 2 * (exp 1 * deg κ)) * (exp 1 * deg κ * w κ * q i) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (sq_nonneg _)) ?_
          exact mul_nonneg (mul_nonneg (by positivity) w0) (hq i)
      _ = _ := by ring
  · have a := take_two κ q hq h1 i j h
    calc _ = (σ i * σ j) * (κ i * κ j * qp q κ) := by ring
      _ ≤ (σ i * σ j) * ((exp 1 * deg κ) ^ 2 * w κ * (q i * q j)) :=
          mul_le_mul_of_nonneg_left a (mul_nonneg (h0 i) (h0 j))
      _ = ((exp 1 * deg κ) ^ 2 * w κ) * ((q i * σ i) * (q j * σ j)) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hi : (q i * σ i) ^ 2 ≤ q i * σ i ^ 2 := by nlinarith [mul_nonneg (hq i) (sq_nonneg (σ i)), qi1 i]
          have hj : (q j * σ j) ^ 2 ≤ q j * σ j ^ 2 := by nlinarith [mul_nonneg (hq j) (sq_nonneg (σ j)), qi1 j]
          nlinarith [sq_nonneg (q i * σ i - q j * σ j)]

theorem quad_sq : dt κ σ ^ 2 * qp q κ ≤
    (exp 1 * deg κ) ^ 2 * w κ * (Fintype.card ι * ∑ i, q i * σ i ^ 2) := by
  calc _ = ∑ i, ∑ j, (κ i * σ i) * (κ j * σ j) * qp q κ := by
        unfold dt; rw [sq, sum_mul_sum, sum_mul]; exact sum_congr rfl fun i _ => sum_mul _ _ _
    _ ≤ ∑ i, ∑ j, (exp 1 * deg κ) ^ 2 * w κ * ((q i * σ i ^ 2 + q j * σ j ^ 2) / 2) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => quad_pair κ q σ hq h1 h0 i j
    _ = _ := by
        simp only [← mul_sum]; rw [pair_sum fun i => q i * σ i ^ 2]

theorem quad_mixed (l : ι) : dt κ σ * σ l * qp q κ ≤
    (exp 1 * deg κ) ^ 2 * w κ * ∑ i, q i * σ i * σ l := by
  have w0 := (w_pos κ).le
  have e1 : (1 : ℝ) ≤ exp 1 := one_le_exp (by norm_num)
  have dd : exp 1 * (deg κ : ℝ) ≤ (exp 1 * deg κ) ^ 2 := by
    rcases Nat.eq_zero_or_pos (deg κ) with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ deg κ := by exact_mod_cast h
      nlinarith [mul_le_mul e1 this (by norm_num) (by positivity)]
  rw [mul_sum, dt, sum_mul, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have a := take_one κ q hq h1 i
  have p : 0 ≤ σ i * σ l := mul_nonneg (h0 i) (h0 l)
  calc _ = (σ i * σ l) * (κ i * qp q κ) := by ring
    _ ≤ (σ i * σ l) * (exp 1 * deg κ * w κ * q i) := mul_le_mul_of_nonneg_left a p
    _ = (exp 1 * deg κ) * (w κ * (q i * σ i * σ l)) := by ring
    _ ≤ (exp 1 * deg κ) ^ 2 * (w κ * (q i * σ i * σ l)) :=
        mul_le_mul_of_nonneg_right dd (mul_nonneg w0 (mul_nonneg (mul_nonneg (hq i) (h0 i)) (h0 l)))
    _ = _ := by ring
end

/-- total rate: 2∑ s_l τ_l ≤ 36 n² (Y+V) -/
theorem rate (s : ι →₀ ℕ) (q σ : ι → ℝ) (V : ℝ) (hV : 0 ≤ V) (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i ≤ 1)
    (h0 : ∀ i, 0 ≤ σ i) (hs : ∀ i, σ i ≤ 1) (h : ∀ i, (deg s : ℝ) * q i ≤ 2 * s i + 12 * V) :
    ∑ l, (2 * s l : ℝ) * (Fintype.card ι * ∑ i, q i * σ i ^ 2 + ∑ i, q i * σ i * σ l) ≤
      36 * (Fintype.card ι : ℝ) ^ 2 * (∑ i, (s i : ℝ) * σ i ^ 2 + V) := by
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hn
  set Y : ℝ := ∑ i, (s i : ℝ) * σ i ^ 2
  set S : ℝ := ∑ i, q i * σ i ^ 2
  have Y0 : 0 ≤ Y := by positivity
  have A : (deg s : ℝ) * S ≤ 2 * Y + 12 * n * V := by
    calc _ = ∑ i, (deg s * q i) * σ i ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, (2 * (s i * σ i ^ 2) + 12 * V) := sum_le_sum fun i _ => by
          have := mul_le_mul_of_nonneg_right (h i) (sq_nonneg (σ i))
          have h2 : σ i ^ 2 ≤ 1 := pow_le_one₀ (h0 i) (hs i)
          nlinarith
      _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp [n]; ring
  have qi1 : ∀ i, q i ≤ 1 := fun i => (single_le_sum (fun j _ => hq j) (mem_univ i)).trans h1
  have B : ∑ l, (2 * s l : ℝ) * ∑ i, q i * σ i * σ l ≤ n * Y + n * (deg s * S) := by
    calc _ = ∑ l, ∑ i, 2 * (s l * σ l) * (q i * σ i) := sum_congr rfl fun l _ => by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ ∑ l, ∑ i, ((s l : ℝ) * σ l ^ 2 + deg s * (q i * σ i ^ 2)) := sum_le_sum fun l _ => sum_le_sum fun i _ => by
          have sl : (s l : ℝ) ≤ deg s := by exact_mod_cast le_deg s l
          have s0 : (0 : ℝ) ≤ s l := Nat.cast_nonneg _
          have a1 : (s l : ℝ) * (q i * σ i) ^ 2 ≤ deg s * (q i * σ i ^ 2) := by
            have : (q i * σ i) ^ 2 ≤ q i * σ i ^ 2 := by nlinarith [mul_nonneg (hq i) (sq_nonneg (σ i)), qi1 i]
            exact mul_le_mul sl this (sq_nonneg _) (by positivity)
          nlinarith [mul_nonneg s0 (sq_nonneg (σ l - q i * σ i))]
      _ = _ := by simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]; ring
  have C : ∑ l, (2 * s l : ℝ) * (n * S) = 2 * n * (deg s * S) := by
    rw [← sum_mul, ← mul_sum]; unfold deg; push_cast; ring
  simp only [mul_add, sum_add_distrib]
  rw [C]
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  rcases isEmpty_or_nonempty ι with hE | hN
  · simp [Y, S, n]
  · have n1 : 1 ≤ n := by rw [hn]; exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := ι))
    have : n ≤ n ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left A n0, mul_le_mul_of_nonneg_right this Y0]

/-- the majorant; a bounds the coefficients of ζ and e -/
noncomputable def Dser (a : (ι →₀ ℕ) → ℝ) : MvPowerSeries ι ℝ≥0∞ := fun κ =>
  ENNReal.ofReal (144 * (Fintype.card ι : ℝ) ^ 2 * ((exp 1 * deg κ) ^ 2 * w κ * a κ))

theorem cos_factor {c σ y : ℝ} (hc : c ≤ exp (-(σ ^ 2 / 2))) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hy : 0 ≤ y) :
    c + y ≤ exp (-(σ ^ 2 / 2) + 2 * y) := by
  have a : exp (σ ^ 2 / 2) ≤ 2 := by
    have : exp (σ ^ 2 / 2) ≤ exp (log 2) := exp_le_exp.mpr (by nlinarith [log_two_gt_d9])
    rwa [exp_log (by norm_num)] at this
  have b : 1 ≤ 2 * exp (-(σ ^ 2 / 2)) := by
    have : exp (σ ^ 2 / 2) * exp (-(σ ^ 2 / 2)) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (-(σ ^ 2 / 2))]
  rw [exp_add]
  nlinarith [add_one_le_exp (2 * y), exp_pos (-(σ ^ 2 / 2)), mul_le_mul_of_nonneg_left (add_one_le_exp (2 * y)) (exp_pos (-(σ ^ 2 / 2))).le]

theorem pointwise [Nonempty ι] (s : ι →₀ ℕ) (σ : ι → ℝ) (h0 : ∀ i, 0 ≤ σ i) (hs : ∀ i, σ i ≤ 1)
    (a : (ι →₀ ℕ) → ℝ) (ha : ∀ κ, 0 ≤ a κ) (X : ι → MvPowerSeries ι ℂ) (E : MvPowerSeries ι ℂ)
    (X0 : ∀ l, ‖MvPowerSeries.coeff 0 (X l)‖ ≤ exp (-(σ l ^ 2 / 2)))
    (Xk : ∀ l κ, κ ≠ 0 → ‖MvPowerSeries.coeff κ (X l)‖ ≤ a κ * (dt κ σ * (dt κ σ + σ l)))
    (E0 : MvPowerSeries.coeff 0 E = 1) (Ek : ∀ κ, κ ≠ 0 → ‖MvPowerSeries.coeff κ E‖ ≤ a κ * dt κ σ ^ 2)
    (K : ι →₀ ℕ) :
    ENNReal.ofReal (w (s + K)) * ‖MvPowerSeries.coeff K ((∏ l, X l ^ (2 * s l)) * E)‖ₑ ≤
      ENNReal.ofReal (2 * w s * exp (-((∑ i, (s i : ℝ) * σ i ^ 2) / 2))) * geo (Dser a) K := by
  set q := dir (s + K)
  have hq := dir_nonneg (s + K)
  have h1 := dir_sum (s + K)
  obtain ⟨V, hV, hw, hr⟩ := entropy s q hq h1
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hn
  have n1 : (1 : ℝ) ≤ n := by rw [hn]; exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := ι))
  set x : ℝ := 1 / (144 * n ^ 2)
  have xpos : 0 < x := by positivity
  have x1 : x ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  set τ : ι → ℝ := fun l => n * ∑ i, q i * σ i ^ 2 + ∑ i, q i * σ i * σ l
  have τ0 : ∀ l, 0 ≤ τ l := fun l => add_nonneg
    (mul_nonneg (by positivity) (sum_nonneg fun i _ => mul_nonneg (hq i) (sq_nonneg _)))
    (sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hq i) (h0 i)) (h0 l))
  set Q : (ι →₀ ℕ) → ℝ≥0∞ := fun κ => ENNReal.ofReal (qp q κ)
  have Qa : ∀ a b, Q (a + b) = Q a * Q b := fun a b => by
    simp only [Q, qp_add]; exact ENNReal.ofReal_mul (qp_nonneg hq a)
  have Q0 : Q 0 = 1 := by simp [Q, qp]
  have coD : ∀ κ (t : ℝ), 0 ≤ t → ENNReal.ofReal (x * t) * MvPowerSeries.coeff κ (Dser a) =
      ENNReal.ofReal ((exp 1 * deg κ) ^ 2 * w κ * a κ * t) := fun κ t ht => by
    change _ * ENNReal.ofReal _ = _
    rw [← ENNReal.ofReal_mul (mul_nonneg xpos.le ht)]
    congr 1; rw [← hn]; simp only [x]; field_simp
  have hE : Dom Q (geo (Dser a)) (E * 1) ((1 + ENNReal.ofReal (x * 1)) * 1) := by
    refine dom_step Qa (dom_one Q0 _) fun κ => ?_
    rw [coD κ 1 zero_le_one]
    by_cases h : κ = 0
    · subst h; simp [E0, Q0]
    · rw [if_neg h, zero_add, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : (1 : ℝ) ≤ exp 1 := one_le_exp (by norm_num)
      have b1 : dt κ σ ^ 2 ≤ (exp 1 * deg κ) ^ 2 := by
        refine pow_le_pow_left₀ (dt_nonneg κ h0) ((dt_le κ hs).trans ?_) 2
        nlinarith [Nat.cast_nonneg (α := ℝ) (deg κ)]
      calc _ ≤ (a κ * dt κ σ ^ 2) * w κ := mul_le_mul (Ek κ h) (qp_le_w κ q hq h1) (qp_nonneg hq κ) (mul_nonneg (ha κ) (sq_nonneg _))
        _ ≤ (a κ * (exp 1 * deg κ) ^ 2) * w κ := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b1 (ha κ)) (w_pos κ).le
        _ = _ := by ring
  have hX : ∀ l κ, ‖MvPowerSeries.coeff κ (X l)‖ₑ * Q κ ≤
      (if κ = 0 then ENNReal.ofReal (exp (-(σ l ^ 2 / 2)) ) else 0) + ENNReal.ofReal (x * τ l) * MvPowerSeries.coeff κ (Dser a) := fun l κ => by
    rw [coD κ _ (τ0 l)]
    by_cases h : κ = 0
    · subst h; rw [if_pos rfl, Q0, mul_one, ← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal (X0 l)).trans le_self_add
    · rw [if_neg h, zero_add, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have b1 := quad_sq κ q σ hq h1 h0
      have b2 := quad_mixed κ q σ hq h1 h0 l
      calc _ ≤ (a κ * (dt κ σ * (dt κ σ + σ l))) * qp q κ := mul_le_mul_of_nonneg_right (Xk l κ h) (qp_nonneg hq κ)
        _ = a κ * (dt κ σ ^ 2 * qp q κ + dt κ σ * σ l * qp q κ) := by ring
        _ ≤ a κ * ((exp 1 * deg κ) ^ 2 * w κ * (n * ∑ i, q i * σ i ^ 2) + (exp 1 * deg κ) ^ 2 * w κ * ∑ i, q i * σ i * σ l) :=
            mul_le_mul_of_nonneg_left (add_le_add b1 b2) (ha κ)
        _ = _ := by simp only [τ]; ring
  have key := dom_prod Qa hE hX (fun l => 2 * s l) univ K
  rw [mul_one] at key
  have c1 : (∏ l, (ENNReal.ofReal (exp (-(σ l ^ 2 / 2))) + ENNReal.ofReal (x * τ l)) ^ (2 * s l)) * ((1 + ENNReal.ofReal (x * 1)) * 1) ≤
      ENNReal.ofReal (2 * exp (-((∑ i, (s i : ℝ) * σ i ^ 2) / 2) + V / 2)) := by
    have p1 : ∀ l, (ENNReal.ofReal (exp (-(σ l ^ 2 / 2))) + ENNReal.ofReal (x * τ l)) ^ (2 * s l) ≤
        ENNReal.ofReal (exp ((2 * s l : ℕ) * (-(σ l ^ 2 / 2) + 2 * (x * τ l)))) := fun l => by
      rw [← ENNReal.ofReal_add (exp_pos _).le (mul_nonneg xpos.le (τ0 l)), exp_natCast_mul, ENNReal.ofReal_pow (exp_pos _).le]
      gcongr
      exact cos_factor le_rfl (h0 l) (hs l) (mul_nonneg xpos.le (τ0 l))
    have p2 : (1 + ENNReal.ofReal (x * 1)) * 1 ≤ ENNReal.ofReal 2 := by
      rw [mul_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine (mul_le_mul' (Finset.prod_le_prod fun l _ => p1 l) p2).trans ?_
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le), ← exp_sum, ← ENNReal.ofReal_mul (exp_pos _).le, mul_comm]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
    have R := rate s q σ V hV hq h1 h0 hs hr
    have R2 := mul_le_mul_of_nonneg_left R (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) xpos.le)
    have xe : 2 * x * (36 * n ^ 2 * (∑ i, (s i : ℝ) * σ i ^ 2 + V)) = (∑ i, (s i : ℝ) * σ i ^ 2 + V) / 2 := by
      simp only [x]; field_simp; ring
    rw [xe] at R2
    calc _ = -(∑ i, (s i : ℝ) * σ i ^ 2) + 2 * x * ∑ l, (2 * s l : ℝ) * τ l := by
          rw [mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun l _ => by push_cast; ring
      _ ≤ _ := by linarith
  have key2 := key.trans (mul_le_mul_left c1 _)
  have ws : w (s + K) = qp q s * qp q K := w_add s K
  calc _ = ENNReal.ofReal (qp q s) * (‖MvPowerSeries.coeff K ((∏ l, X l ^ (2 * s l)) * E)‖ₑ * Q K) := by
        rw [ws, ENNReal.ofReal_mul (qp_nonneg hq s)]; ring
    _ ≤ ENNReal.ofReal (w s * exp (-V)) * (ENNReal.ofReal (2 * exp (-((∑ i, (s i : ℝ) * σ i ^ 2) / 2) + V / 2)) * geo (Dser a) K) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hw) key2
    _ ≤ _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (w_pos s).le (exp_pos _).le)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [exp_add]
        have : exp (-V) * exp (V / 2) ≤ 1 := by rw [← exp_add]; exact exp_le_one_iff.mpr (by linarith)
        have wp := w_pos s
        have ep := exp_pos (-((∑ i, (s i : ℝ) * σ i ^ 2) / 2))
        calc _ = 2 * w s * exp (-((∑ i, (s i : ℝ) * σ i ^ 2) / 2)) * (exp (-V) * exp (V / 2)) := by ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity) this
end Treschev.N
