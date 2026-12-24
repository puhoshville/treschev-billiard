import Treschev.N.Torus
import Treschev.Arc
import Treschev.N.Gauss
/-! # n dimensions: the averaging operator and Lemma 1 -/
open Finset Real MvPowerSeries MeasureTheory
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ζ : ι → MvPowerSeries (ι ⊕ ι) ℂ} {e : MvPowerSeries (ι ⊕ ι) ℂ}

/-- coefficient of c^t in the average ⟨ζ^{2s} e⟩ -/
noncomputable def P (ζ : ι → MvPowerSeries (ι ⊕ ι) ℂ) (e : MvPowerSeries (ι ⊕ ι) ℂ) (t s : ι →₀ ℕ) : ℂ :=
  coeff (jk (t, t)) (zpow ζ e s)
noncomputable def pp (s : ι →₀ ℕ) : ℝ := ∏ i, Treschev.p (s i)
theorem pp_pos (s : ι →₀ ℕ) : 0 < pp s := prod_pos fun i _ => p_pos _

/-- half circle -/
noncomputable def arc : Measure ℝ := volume.restrict (Set.Ioc (-(π / 2)) (π / 2))
instance : IsFiniteMeasure arc := by unfold arc; infer_instance
noncomputable def arcs (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ : ι => arc
instance : IsFiniteMeasure (arcs ι) := by unfold arcs; infer_instance
theorem int_arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ b, f b ∂arc = ∫ b in (-(π / 2))..(π / 2), f b := by
  rw [arc, intervalIntegral.integral_of_le (by linarith [pi_pos])]

theorem phase_exp (p : (ι →₀ ℕ) × (ι →₀ ℕ)) (b : ι → ℝ) :
    Complex.exp (phase p b * Complex.I) = ∏ i, Complex.exp ((((p.1 i : ℤ) - p.2 i : ℤ) : ℂ) * Complex.I * b i) := by
  rw [← Complex.exp_sum, phase]; congr 1; push_cast; rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem average_T (F : MvPowerSeries (ι ⊕ ι) ℂ) (t : ι →₀ ℕ) :
    ∫ b, coeff (2 • t) (T b F) ∂(arcs ι) = (π : ℂ) ^ Fintype.card ι * coeff (jk (t, t)) F := by
  simp only [coeff_T]
  rw [integral_finsetSum]
  · simp only [integral_mul_const, phase_exp, arcs]
    rw [sum_eq_single (t, t)]
    · congr 1
      rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun i (x : ℝ) => Complex.exp ((((t i : ℤ) - t i : ℤ) : ℂ) * Complex.I * (x : ℂ)))]
      simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, int_arc, intervalIntegral.integral_const]
      rw [prod_const, card_univ]; congr 1; simp
    · rintro ⟨j, k⟩ hp hne
      have hp' : ∀ i, j i + k i = 2 * t i := fun i => by simpa using DFunLike.congr_fun (HasAntidiagonal.mem_antidiagonal.mp hp) i
      obtain ⟨i, hi⟩ : ∃ i, j i ≠ t i := by
        by_contra hc; push Not at hc
        exact hne (Prod.ext (Finsupp.ext hc) (Finsupp.ext fun i => by have := hp' i; have := hc i; simp only at *; omega))
      rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun i (x : ℝ) => Complex.exp ((((j i : ℤ) - k i : ℤ) : ℂ) * Complex.I * (x : ℂ))),
        prod_eq_zero (mem_univ i), zero_mul]
      rw [int_arc, show ((j i : ℤ) - k i : ℤ) = 2 * ((j i : ℤ) - t i) by have := hp' i; omega]
      exact int_exp _ (by omega)
    · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (by ext i; simp; ring)) h
  · intro p _
    refine Integrable.mul_const ?_ _
    refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun b => ?_)
    · exact (by unfold phase; fun_prop : Continuous fun b : ι → ℝ => Complex.exp (phase p b * Complex.I)).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]

theorem arc_gauss (n : ℕ) : ∫ b, exp (-((n : ℝ) * |sin b| ^ 2 / 2)) ∂arc ≤ 9 * Treschev.p n := by
  rw [int_arc]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [Treschev.p]; linarith [pi_lt_d2]
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h
  have g := gauss_arc (4 * n) (by positivity)
  have e1 : ∀ b : ℝ, exp (-((n : ℝ) * |sin b| ^ 2 / 2)) = exp (-(4 * n * sin b ^ 2 / 8)) := fun b => by
    rw [sq_abs]; congr 1; ring
  simp only [e1]
  refine g.trans ?_
  have pl := p_lower n
  have s0 : 0 < √(1 + 4 * (n : ℝ)) := by positivity
  have pi3 : π ^ 3 < 32 := by
    calc π ^ 3 < 3.15 ^ 3 := pow_lt_pow_left₀ pi_lt_d2 pi_pos.le (by norm_num)
      _ < 32 := by norm_num
  have : √(π / (4 * n / (2 * π ^ 2))) * √(1 + 4 * (n : ℝ)) ≤ 9 := by
    rw [← sqrt_mul (by positivity), sqrt_le_left (by norm_num)]
    have : π / (4 * n / (2 * π ^ 2)) = π ^ 3 / (2 * n) := by field_simp; ring
    rw [this, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos pi_pos 3]
  have r0 : 0 ≤ √(π / (4 * n / (2 * π ^ 2))) := sqrt_nonneg _
  calc _ ≤ √(π / (4 * n / (2 * π ^ 2))) * (√(1 + 4 * (n : ℝ)) * Treschev.p n) := le_mul_of_one_le_right r0 pl
    _ = _ * Treschev.p n := by rw [← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right this (p_pos n).le

theorem lint_gauss (s : ι →₀ ℕ) :
    ∫⁻ b, ENNReal.ofReal (exp (-((∑ i, (s i : ℝ) * |sin (b i)| ^ 2) / 2))) ∂(arcs ι) ≤
      ENNReal.ofReal (9 ^ Fintype.card ι * pp s) := by
  have c : Continuous fun b : ι → ℝ => exp (-((∑ i, (s i : ℝ) * |sin (b i)| ^ 2) / 2)) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · refine ENNReal.ofReal_le_ofReal ?_
    have : ∀ b : ι → ℝ, exp (-((∑ i, (s i : ℝ) * |sin (b i)| ^ 2) / 2)) = ∏ i, exp (-((s i : ℝ) * |sin (b i)| ^ 2 / 2)) := fun b => by
      rw [← exp_sum, sum_neg_distrib, sum_div]
    simp only [this, arcs]
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i x => exp (-((s i : ℝ) * |sin x| ^ 2 / 2))), pp, ← card_univ, ← prod_const, ← prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun _ => (exp_pos _).le) fun i _ => arc_gauss (s i)
  · refine Integrable.of_bound (C := 1) c.aestronglyMeasurable (Filter.Eventually.of_forall fun b => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    have : 0 ≤ ∑ i, (s i : ℝ) * |sin (b i)| ^ 2 := by positivity
    linarith
  · exact Filter.Eventually.of_forall fun b => (exp_pos _).le

theorem P_lower (h : Adapted ζ e) {s t : ι →₀ ℕ} (hs : ¬ s ≤ t) : P ζ e t s = 0 := by
  have := average_T (zpow ζ e s) t
  simp only [coeff_T_zpow h, hs, ite_false, integral_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast pi_ne_zero))

theorem P_formula (h : Adapted ζ e) (s K : ι →₀ ℕ) :
    (π : ℂ) ^ Fintype.card ι * P ζ e (s + K) s = ∫ b, coeff K ((∏ l, Xc ζ b l ^ (2 * s l)) * Ec e b) ∂(arcs ι) := by
  have := average_T (zpow ζ e s) (s + K)
  rw [P, ← this]
  simp only [coeff_T_zpow h, le_add_iff_nonneg_right, zero_le, ite_true, add_tsub_cancel_left]

/-- the diagonal is exactly p_s -/
theorem P_diag (h : Adapted ζ e) (s : ι →₀ ℕ) : P ζ e s s = (pp s : ℂ) := by
  have := P_formula h s 0
  rw [add_zero] at this
  have c : ∀ b, coeff 0 ((∏ l, Xc ζ b l ^ (2 * s l)) * Ec e b) = ((∏ l, cos (b l) ^ (2 * s l) : ℝ) : ℂ) := fun b => by
    have e1 : coeff 0 (Ec e b) = 1 := E_zero h b
    have x1 : ∀ l, coeff 0 (Xc ζ b l) = (cos (b l) : ℂ) := X_zero h b
    simp only [coeff_zero_eq_constantCoeff_apply, map_mul, map_prod, map_pow] at *
    rw [e1, mul_one]; push_cast; exact prod_congr rfl fun l _ => by rw [x1 l]; push_cast; rfl
  simp only [c] at this
  rw [integral_complex_ofReal, arcs, integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i x => cos x ^ (2 * s i))] at this
  simp only [int_arc, integral_cos, prod_mul_distrib, prod_const, card_univ] at this
  push_cast at this
  have pc : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  exact mul_left_cancel₀ (pow_ne_zero (Fintype.card ι) pc) (by rw [this, pp]; push_cast; rfl)

/-- a single entry of a column -/
theorem entry [Nonempty ι] (h : Adapted ζ e) (s K : ι →₀ ℕ) :
    ENNReal.ofReal (π ^ Fintype.card ι) * (ENNReal.ofReal (w (s + K)) * ‖P ζ e (s + K) s‖ₑ) ≤
      ENNReal.ofReal (2 * 9 ^ Fintype.card ι * w s * pp s) * geo (Dser (sz ζ e)) K := by
  have f := congrArg (fun x : ℂ => ‖x‖ₑ) (P_formula h s K)
  simp only [eNorm_mul, eNorm_pow] at f
  have pe : ‖(π : ℂ)‖ₑ ^ Fintype.card ι = ENNReal.ofReal (π ^ Fintype.card ι) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg pi_pos.le, ENNReal.ofReal_pow pi_pos.le]
  rw [pe] at f
  calc _ = ENNReal.ofReal (w (s + K)) * ‖∫ b, coeff K ((∏ l, Xc ζ b l ^ (2 * s l)) * Ec e b) ∂(arcs ι)‖ₑ := by rw [← f]; ring
    _ ≤ ENNReal.ofReal (w (s + K)) * ∫⁻ b, ‖coeff K ((∏ l, Xc ζ b l ^ (2 * s l)) * Ec e b)‖ₑ ∂(arcs ι) := by
        gcongr; exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ b, ENNReal.ofReal (w (s + K)) * ‖coeff K ((∏ l, Xc ζ b l ^ (2 * s l)) * Ec e b)‖ₑ ∂(arcs ι) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ b, ENNReal.ofReal (exp (-((∑ i, (s i : ℝ) * |sin (b i)| ^ 2) / 2))) * (ENNReal.ofReal (2 * w s) * geo (Dser (sz ζ e)) K) ∂(arcs ι) := by
        refine lintegral_mono fun b => ?_
        refine (pointwise s (fun i => |sin (b i)|) (fun _ => abs_nonneg _) (fun _ => abs_sin_le_one _) (sz ζ e) (sz_nonneg ζ e)
          (Xc ζ b) (Ec e b) (X_zero_norm h b) (fun l κ hκ => X_bound h b l κ hκ) (E_zero h b) (fun κ hκ => E_bound h b κ hκ) K).trans (le_of_eq ?_)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le]; congr 2; ring
    _ = (∫⁻ b, ENNReal.ofReal (exp (-((∑ i, (s i : ℝ) * |sin (b i)| ^ 2) / 2))) ∂(arcs ι)) * (ENNReal.ofReal (2 * w s) * geo (Dser (sz ζ e)) K) :=
        lintegral_mul_const _ (by fun_prop)
    _ ≤ ENNReal.ofReal (9 ^ Fintype.card ι * pp s) * (ENNReal.ofReal (2 * w s) * geo (Dser (sz ζ e)) K) := by
        gcongr; exact lint_gauss s
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (pp_pos s).le)]; congr 2; ring

/-- polynomial weight times ρ^{2|K|} -/
noncomputable def Wt (ρ : ℝ) (K : ι →₀ ℕ) : ℝ := (∏ i, √(1 + 4 * (K i : ℝ))) * ρ ^ (2 * deg K)
theorem Wt_add {ρ : ℝ} (hρ : 0 ≤ ρ) (a b : ι →₀ ℕ) : Wt ρ (a + b) ≤ Wt ρ a * Wt ρ b := by
  unfold Wt; rw [deg_add]
  calc _ ≤ (∏ i, √(1 + 4 * (a i : ℝ)) * √(1 + 4 * (b i : ℝ))) * ρ ^ (2 * (deg a + deg b)) := by
        refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => sqrt_nonneg _) fun i _ => ?_) (by positivity)
        rw [← sqrt_mul (by positivity)]; refine sqrt_le_sqrt ?_
        rw [add_apply]; push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (a i)) (Nat.cast_nonneg (α := ℝ) (b i))]
    _ = _ := by rw [prod_mul_distrib, mul_add, pow_add]; ring

theorem pp_ratio (s K : ι →₀ ℕ) : pp s ≤ (∏ i, √(1 + 4 * (K i : ℝ))) * pp (s + K) := by
  unfold pp; rw [← prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => (p_pos _).le) fun i _ => p_ratio (s i) (K i)

/-- the smallness parameter: a weighted norm of ζ - (z+w)/2 and e - 1 on the ball of radius ρ -/
noncomputable def small (ζ : ι → MvPowerSeries (ι ⊕ ι) ℂ) (e : MvPowerSeries (ι ⊕ ι) ℂ) (ρ : ℝ) : ℝ≥0∞ :=
  Nw (fun K => ENNReal.ofReal (Wt ρ K)) (Dser (sz ζ e))

/-- **Column estimate in n dimensions**: uniform in s, no loss of radius. -/
theorem column [Nonempty ι] (h : Adapted ζ e) {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ι →₀ ℕ) :
    ∑' K, (if K = 0 then 0 else ‖P ζ e (s + K) s‖ₑ * ENNReal.ofReal (w (s + K) * ρ ^ (2 * deg (s + K)) / pp (s + K))) ≤
      ENNReal.ofReal (2 * 9 ^ Fintype.card ι) * (small ζ e ρ * (1 - small ζ e ρ)⁻¹) * ENNReal.ofReal (w s * ρ ^ (2 * deg s)) := by
  have hP : ∀ a b : ι →₀ ℕ, ENNReal.ofReal (Wt ρ (a + b)) ≤ ENNReal.ofReal (Wt ρ a) * ENNReal.ofReal (Wt ρ b) := fun a b => by
    rw [← ENNReal.ofReal_mul (by unfold Wt; positivity)]; exact ENNReal.ofReal_le_ofReal (Wt_add hρ a b)
  have g := geo_tail (P := fun K => ENNReal.ofReal (Wt ρ K)) hP (Dser (sz ζ e))
  have one : (1 : ℝ) ≤ π ^ Fintype.card ι := one_le_pow₀ (by linarith [pi_gt_three])
  calc _ ≤ ∑' K, ENNReal.ofReal (2 * 9 ^ Fintype.card ι) * ENNReal.ofReal (w s * ρ ^ (2 * deg s)) *
        (if K = 0 then 0 else geo (Dser (sz ζ e)) K * ENNReal.ofReal (Wt ρ K)) := by
        refine ENNReal.tsum_le_tsum fun K => ?_
        split_ifs with hK
        · simp
        have en := entry h s K
        have en2 : ENNReal.ofReal (w (s + K)) * ‖P ζ e (s + K) s‖ₑ ≤ ENNReal.ofReal (2 * 9 ^ Fintype.card ι * w s * pp s) * geo (Dser (sz ζ e)) K :=
          (le_mul_of_one_le_left' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal one)).trans en
        have p1 := pp_pos (s + K)
        have w0 := (w_pos s).le
        have w1 := (w_pos (s + K)).le
        calc _ = (ENNReal.ofReal (w (s + K)) * ‖P ζ e (s + K) s‖ₑ) * ENNReal.ofReal (ρ ^ (2 * deg (s + K)) / pp (s + K)) := by
              rw [mul_div_assoc, ENNReal.ofReal_mul w1]; ring
          _ ≤ (ENNReal.ofReal (2 * 9 ^ Fintype.card ι * w s * pp s) * geo (Dser (sz ζ e)) K) * ENNReal.ofReal (ρ ^ (2 * deg (s + K)) / pp (s + K)) := by gcongr
          _ = ENNReal.ofReal ((2 * 9 ^ Fintype.card ι * w s * pp s) * (ρ ^ (2 * deg (s + K)) / pp (s + K))) * geo (Dser (sz ζ e)) K := by
              rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (pp_pos s).le)]; ring
          _ ≤ ENNReal.ofReal ((2 * 9 ^ Fintype.card ι) * (w s * ρ ^ (2 * deg s)) * Wt ρ K) * geo (Dser (sz ζ e)) K := by
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
              have r := (div_le_iff₀ p1).mpr (pp_ratio s K)
              have : (2 * 9 ^ Fintype.card ι * w s * pp s) * (ρ ^ (2 * deg (s + K)) / pp (s + K)) =
                  (2 * 9 ^ Fintype.card ι * w s * ρ ^ (2 * deg (s + K))) * (pp s / pp (s + K)) := by ring
              rw [this]
              refine (mul_le_mul_of_nonneg_left r (by positivity)).trans (le_of_eq ?_)
              rw [Wt, deg_add, mul_add, pow_add]; ring
          _ = _ := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]; ring
    _ = ENNReal.ofReal (2 * 9 ^ Fintype.card ι) * ENNReal.ofReal (w s * ρ ^ (2 * deg s)) *
        ∑' K, (if K = 0 then 0 else geo (Dser (sz ζ e)) K * ENNReal.ofReal (Wt ρ K)) := ENNReal.tsum_mul_left
    _ ≤ _ := by
        rw [mul_assoc, mul_assoc, mul_comm (small ζ e ρ * _)]; gcongr; exact g
end Treschev.N
