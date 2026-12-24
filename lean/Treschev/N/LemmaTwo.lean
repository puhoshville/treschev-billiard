import Treschev.N.Local
import Treschev.N.Average
/-! # n dimensions: Lemma 2, ζ maps the ball into the ball -/
open Finset Real MvPowerSeries MeasureTheory
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ζ : ι → MvPowerSeries (ι ⊕ ι) ℂ} {e : MvPowerSeries (ι ⊕ ι) ℂ}

/-- the coefficient of z^j w^k from the restrictions to tori -/
theorem fourier (F : MvPowerSeries (ι ⊕ ι) ℂ) (p : (ι →₀ ℕ) × (ι →₀ ℕ)) :
    ∫ b, Complex.exp (-(phase p b * Complex.I)) * coeff (p.1 + p.2) (T b F) ∂(arcs ι) = (π : ℂ) ^ Fintype.card ι * coeff (jk p) F := by
  have E : ∀ (q : (ι →₀ ℕ) × (ι →₀ ℕ)) (b : ι → ℝ), Complex.exp (-(phase p b * Complex.I)) * (Complex.exp (phase q b * Complex.I) * coeff (jk q) F) =
      (∏ i, Complex.exp ((((q.1 i : ℤ) - q.2 i - (p.1 i - p.2 i) : ℤ) : ℂ) * Complex.I * b i)) * coeff (jk q) F := fun q b => by
    rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_sum]
    congr 2
    simp only [phase]; push_cast; rw [sum_mul, sum_mul, ← sum_neg_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [coeff_T, mul_sum, E]
  rw [integral_finsetSum]
  · simp only [integral_mul_const, arcs]
    rw [sum_eq_single p]
    · congr 1
      simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, prod_const_one]
      rw [integral_const, measureReal_def, Measure.pi_univ]
      simp only [arc, Measure.restrict_apply_univ, Real.volume_Ioc, prod_const, card_univ, ENNReal.toReal_pow]
      rw [ENNReal.toReal_ofReal (by linarith [pi_pos])]
      simp
    · rintro ⟨j, k⟩ hq hne
      have hq' : ∀ i, j i + k i = p.1 i + p.2 i := fun i => by simpa using DFunLike.congr_fun (HasAntidiagonal.mem_antidiagonal.mp hq) i
      obtain ⟨i, hi⟩ : ∃ i, j i ≠ p.1 i := by
        by_contra hc; push Not at hc
        exact hne (Prod.ext (Finsupp.ext hc) (Finsupp.ext fun i => by have := hq' i; have := hc i; simp only at *; omega))
      rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun i (x : ℝ) => Complex.exp ((((j i : ℤ) - k i - (p.1 i - p.2 i) : ℤ) : ℂ) * Complex.I * (x : ℂ))),
        prod_eq_zero (mem_univ i), zero_mul]
      rw [int_arc, show ((j i : ℤ) - k i - (p.1 i - p.2 i) : ℤ) = 2 * ((j i : ℤ) - p.1 i) by have := hq' i; omega]
      exact int_exp _ (by omega)
    · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr rfl) h
  · intro q _
    refine Integrable.mul_const ?_ _
    refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun b => ?_)
    · exact (by fun_prop : Continuous fun b : ι → ℝ => ∏ i, Complex.exp ((((q.1 i : ℤ) - q.2 i - (p.1 i - p.2 i) : ℤ) : ℂ) * Complex.I * b i)).aestronglyMeasurable
    · rw [norm_prod]
      refine le_of_eq (prod_eq_one fun i _ => ?_)
      rw [show (((q.1 i : ℤ) - q.2 i - (p.1 i - p.2 i) : ℤ) : ℂ) * Complex.I * b i = (((((q.1 i : ℤ) - q.2 i - (p.1 i - p.2 i) : ℤ) : ℝ) * b i : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _

/-- a bound on every torus bounds the coefficient -/
theorem coeff_le_torus (F : MvPowerSeries (ι ⊕ ι) ℂ) (p : (ι →₀ ℕ) × (ι →₀ ℕ)) {A : ℝ} (h : ∀ b, ‖coeff (p.1 + p.2) (T b F)‖ ≤ A) :
    ‖coeff (jk p) F‖ ≤ A := by
  have f := congrArg norm (fourier F p)
  have b := norm_integral_le_of_norm_le_const (μ := arcs ι) (f := fun b => Complex.exp (-(phase p b * Complex.I)) * coeff (p.1 + p.2) (T b F)) (C := A)
    (Filter.Eventually.of_forall fun b => by
      rw [norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]; exact h b)
  have m : (arcs ι).real Set.univ = π ^ Fintype.card ι := by
    rw [measureReal_def, arcs, Measure.pi_univ]
    simp only [arc, Measure.restrict_apply_univ, Real.volume_Ioc, prod_const, card_univ, ENNReal.toReal_pow]
    rw [ENNReal.toReal_ofReal (by linarith [pi_pos])]; congr 1; ring
  rw [f, m, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg pi_pos.le, mul_comm] at b
  exact le_of_mul_le_mul_right b (by positivity)

/-- the weight r^N of a single point -/
noncomputable def Rw (r : ι → ℝ) (N : ι →₀ ℕ) : ℝ≥0∞ := ENNReal.ofReal (∏ i, r i ^ N i)
omit [DecidableEq ι] in
theorem isW_Rw {r : ι → ℝ} (h : ∀ i, 0 ≤ r i) : IsW (Rw r) where
  zero := by simp [Rw]
  add a b := by
    rw [Rw, Rw, Rw, ← ENNReal.ofReal_mul (prod_nonneg fun i _ => pow_nonneg (h i) _), ← prod_mul_distrib]
    simp [pow_add]
  fin _ := ENNReal.ofReal_ne_top

/-- the real inequality: the perturbation is absorbed by ∑ r_l² sin² b_l -/
theorem ball_real (q σ c τ : ι → ℝ) (ε : ℝ) (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i ≤ 1) (h0 : ∀ i, 0 ≤ σ i) (hs : ∀ i, σ i ≤ 1)
    (c0 : ∀ i, 0 ≤ c i) (hc : ∀ i, c i ^ 2 = 1 - σ i ^ 2) (e0 : 0 ≤ ε) (he : ε * (6 * Fintype.card ι) ≤ 1)
    (ht : ∀ l, τ l = Fintype.card ι * ∑ i, q i * σ i ^ 2 + ∑ i, q i * σ i * σ l) :
    ∑ l, q l * (c l + ε * τ l) ^ 2 ≤ 1 := by
  rcases isEmpty_or_nonempty ι with hE | hN
  · simp
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hn
  have n1 : (1 : ℝ) ≤ n := by rw [hn]; exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := ι))
  set S : ℝ := ∑ i, q i * σ i ^ 2
  set R : ℝ := ∑ i, q i * σ i
  have S0 : 0 ≤ S := sum_nonneg fun i _ => mul_nonneg (hq i) (sq_nonneg _)
  have R0 : 0 ≤ R := sum_nonneg fun i _ => mul_nonneg (hq i) (h0 i)
  have S1 : S ≤ 1 := (sum_le_sum fun i _ => mul_le_of_le_one_right (hq i) (pow_le_one₀ (h0 i) (hs i))).trans h1
  have R1 : R ≤ 1 := (sum_le_sum fun i _ => mul_le_of_le_one_right (hq i) (hs i)).trans h1
  have ht' : ∀ l, τ l = n * S + R * σ l := fun l => by rw [ht, sum_mul]
  have CS : R ^ 2 ≤ S := by
    have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => √(q i)) (fun i => √(q i) * σ i)
    have a : ∀ i, √(q i) * (√(q i) * σ i) = q i * σ i := fun i => by rw [← mul_assoc, mul_self_sqrt (hq i)]
    simp only [a, mul_pow, sq_sqrt (hq _)] at this
    exact this.trans (mul_le_of_le_one_left S0 h1)
  have t0 : ∀ l, 0 ≤ τ l := fun l => by rw [ht']; have := h0 l; positivity
  have t1 : ∀ l, ε * τ l ≤ 1 := fun l => by
    have : τ l ≤ 2 * n := by rw [ht']; nlinarith [mul_le_mul R1 (hs l) (h0 l) zero_le_one]
    nlinarith [mul_le_mul_of_nonneg_left this e0]
  have c1 : ∀ l, c l ≤ 1 := fun l => by nlinarith [hc l, sq_nonneg (σ l), c0 l]
  have A : ∑ l, q l * τ l ≤ 2 * n * S := by
    calc _ = n * S * ∑ l, q l + R * R := by
          rw [sum_congr rfl fun l _ => show q l * τ l = n * S * q l + R * (q l * σ l) by rw [ht']; ring, sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity : 0 ≤ n) S0)]
  calc _ ≤ ∑ l, (q l - q l * σ l ^ 2 + 3 * ε * (q l * τ l)) := sum_le_sum fun l _ => by
        have x0 : 0 ≤ ε * τ l := mul_nonneg e0 (t0 l)
        have : (c l + ε * τ l) ^ 2 ≤ 1 - σ l ^ 2 + 3 * (ε * τ l) := by
          rw [← hc]; nlinarith [t1 l, c1 l, c0 l, mul_le_mul_of_nonneg_right (c1 l) x0, mul_le_mul_of_nonneg_right (t1 l) x0]
        calc _ ≤ q l * (1 - σ l ^ 2 + 3 * (ε * τ l)) := mul_le_mul_of_nonneg_left this (hq l)
          _ = _ := by ring
    _ = ∑ l, q l - S + 3 * ε * ∑ l, q l * τ l := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left A e0]

/-- ζ_l on one torus -/
theorem zeta_torus [Nonempty ι] (h : Adapted ζ e) {ρ : ℝ} (hρ : 0 < ρ) (hs : small ζ e ρ ≤ 1) (r : ι → ℝ) (r0 : ∀ i, 0 ≤ r i)
    (rs : ∑ i, r i ^ 2 ≤ ρ ^ 2) (b : ι → ℝ) : ∃ y : ι → ℝ, (∀ l, 0 ≤ y l) ∧ ∑ l, y l ^ 2 ≤ ρ ^ 2 ∧
      ∀ l, nc (Rw r) (T b (ζ l)) ≤ ENNReal.ofReal (y l) := by
  set q : ι → ℝ := fun i => (r i / ρ) ^ 2
  set σ : ι → ℝ := fun i => |sin (b i)|
  have hq : ∀ i, 0 ≤ q i := fun i => sq_nonneg _
  have h1 : ∑ i, q i ≤ 1 := by simp only [q, div_pow]; rw [← sum_div]; exact div_le_one_of_le₀ rs (sq_nonneg _)
  have h0 : ∀ i, 0 ≤ σ i := fun i => abs_nonneg _
  have hs1 : ∀ i, σ i ≤ 1 := fun i => abs_sin_le_one _
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hn
  have n1 : (1 : ℝ) ≤ n := by rw [hn]; exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := ι))
  set ε : ℝ := 1 / (144 * n ^ 2)
  have e0 : 0 < ε := by positivity
  set τ : ι → ℝ := fun l => n * ∑ i, q i * σ i ^ 2 + ∑ i, q i * σ i * σ l
  have t0 : ∀ l, 0 ≤ τ l := fun l => add_nonneg
    (mul_nonneg (by positivity) (sum_nonneg fun i _ => mul_nonneg (hq i) (sq_nonneg _)))
    (sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hq i) (h0 i)) (h0 l))
  have B := ball_real q σ (fun i => |cos (b i)|) τ ε hq h1 h0 hs1 (fun _ => abs_nonneg _)
    (fun i => by simp only [σ, sq_abs]; exact cos_sq' _) e0.le (by
      simp only [ε]; rw [← hn, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; nlinarith) (fun l => rfl)
  refine ⟨fun l => r l * (|cos (b l)| + ε * τ l), fun l => mul_nonneg (r0 l) (add_nonneg (abs_nonneg _) (mul_nonneg e0.le (t0 l))), ?_, fun l => ?_⟩
  · calc _ = ρ ^ 2 * ∑ l, q l * (|cos (b l)| + ε * τ l) ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun l _ => ?_
          simp only [q]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) B
  -- the sum over exponents 2κ + e_l
  have inj : Function.Injective fun κ : ι →₀ ℕ => 2 • κ + Finsupp.single l 1 := fun a c hac => by
    ext i; have := DFunLike.congr_fun hac i; simp at this; omega
  have red : nc (Rw r) (T b (ζ l)) = ∑' κ : ι →₀ ℕ, ‖coeff κ (Xc ζ b l)‖ₑ * Rw r (2 • κ + Finsupp.single l 1) := by
    rw [nc, ← inj.tsum_eq]
    · rfl
    · intro N hN
      by_contra hc
      refine hN ?_
      have : coeff N (T b (ζ l)) = 0 := by
        rw [coeff_T]; exact sum_eq_zero fun p hp => by
          rw [h.z_par l N (fun κ hκ => hc ⟨κ, hκ.symm⟩) p hp, mul_zero]
      simp [this]
  have rw1 : ∀ κ : ι →₀ ℕ, ∏ i, r i ^ (2 • κ + Finsupp.single l 1 : ι →₀ ℕ) i = r l * (ρ ^ (2 * deg κ) * qp q κ) := fun κ => by
    have a : ∏ i, r i ^ (Finsupp.single l 1 : ι →₀ ℕ) i = r l := by
      rw [prod_eq_single l (fun j _ hj => by simp [hj.symm]) (by simp)]; simp
    simp only [Finsupp.add_apply, pow_add, prod_mul_distrib, a]
    rw [mul_comm, qp, deg, mul_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    congr 1; refine prod_congr rfl fun i _ => ?_
    simp only [q, Finsupp.smul_apply, smul_eq_mul, pow_mul, ← mul_pow]; congr 1; field_simp
  rw [red]
  calc _ ≤ ∑' κ : ι →₀ ℕ, ENNReal.ofReal (r l) * ((if κ = 0 then ENNReal.ofReal |cos (b l)| else 0) +
        ENNReal.ofReal (ε * τ l) * (coeff κ (Dser (sz ζ e)) * ENNReal.ofReal (Wt ρ κ))) := by
        refine ENNReal.tsum_le_tsum fun κ => ?_
        rw [Rw, rw1, ENNReal.ofReal_mul (r0 l), mul_left_comm]
        gcongr
        by_cases hκ : κ = 0
        · subst hκ; rw [ite_eq_left rfl, X_zero h, ← ofReal_norm, Complex.norm_real, norm_eq_abs]
          simp [qp]
        · rw [ite_eq_right hκ, zero_add]
          change _ ≤ _ * (ENNReal.ofReal _ * _)
          have q0 := qp_nonneg hq κ
          have w0 := w_pos κ
          have z0 := sz_nonneg ζ e κ
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg e0.le (t0 l))]
          refine ENNReal.ofReal_le_ofReal ?_
          have b1 := quad_sq κ q σ hq h1 h0
          have b2 := quad_mixed κ q σ hq h1 h0 l
          have wt : ρ ^ (2 * deg κ) ≤ Wt ρ κ := by
            unfold Wt
            refine le_mul_of_one_le_left (by positivity) (Finset.one_le_prod₀ fun i _ => ?_)
            rw [one_le_sqrt]; have : (0 : ℝ) ≤ κ i := Nat.cast_nonneg _; linarith
          calc _ ≤ (sz ζ e κ * (dt κ σ * (dt κ σ + σ l))) * (ρ ^ (2 * deg κ) * qp q κ) :=
                mul_le_mul_of_nonneg_right (X_bound h b l κ hκ) (by positivity)
            _ = ρ ^ (2 * deg κ) * (sz ζ e κ * (dt κ σ ^ 2 * qp q κ + dt κ σ * σ l * qp q κ)) := by ring
            _ ≤ Wt ρ κ * (sz ζ e κ * ((exp 1 * deg κ) ^ 2 * w κ * (n * ∑ i, q i * σ i ^ 2) + (exp 1 * deg κ) ^ 2 * w κ * ∑ i, q i * σ i * σ l)) := by
                have := h0 l
                have := dt_nonneg κ h0
                refine mul_le_mul wt (mul_le_mul_of_nonneg_left (add_le_add b1 b2) z0) (by positivity) (by unfold Wt; positivity)
            _ = _ := by
                simp only [τ, ε]; rw [← hn]
                generalize ∑ i, q i * σ i * σ l = u
                field_simp
    _ = ENNReal.ofReal (r l) * (ENNReal.ofReal |cos (b l)| + ENNReal.ofReal (ε * τ l) * small ζ e ρ) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, tsum_ite_eq, ENNReal.tsum_mul_left]; rfl
    _ ≤ ENNReal.ofReal (r l) * (ENNReal.ofReal |cos (b l)| + ENNReal.ofReal (ε * τ l) * 1) := by gcongr
    _ = _ := by
        rw [mul_one, ← ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg e0.le (t0 l)), ← ENNReal.ofReal_mul (r0 l)]

/-- every coefficient of ζ^N, at the same radius -/
theorem zeta_coeff [Nonempty ι] (h : Adapted ζ e) {ρ : ℝ} (hρ : 0 < ρ) (hs : small ζ e ρ ≤ 1) (N : ι →₀ ℕ) (x : ι ⊕ ι →₀ ℕ) :
    ‖coeff x (∏ l, ζ l ^ N l)‖ₑ * Wb ρ x ≤ Wn ρ N := by
  set p := Finsupp.sumFinsuppAddEquivProdFinsupp x
  have xp : x = jk p := by simp [jk, p]
  obtain ⟨r, r0, rs, rK⟩ := W_attained hρ.le (p.1 + p.2)
  have W0 := W_nonneg hρ.le N
  have R0 : 0 ≤ ∏ i, r i ^ (p.1 + p.2 : ι →₀ ℕ) i := prod_nonneg fun i _ => pow_nonneg (r0 i) _
  have tor : ∀ b, ‖coeff (p.1 + p.2) (T b (∏ l, ζ l ^ N l))‖ * ∏ i, r i ^ (p.1 + p.2 : ι →₀ ℕ) i ≤ W ρ N := fun b => by
    obtain ⟨y, y0, ys, yb⟩ := zeta_torus h hρ hs r r0 rs b
    have := (nc_coeff (P := Rw r) (T b (∏ l, ζ l ^ N l)) (p.1 + p.2)).trans (show _ ≤ ENNReal.ofReal (W ρ N) by
      rw [map_prod]; simp only [map_pow]
      refine (nc_prod (isW_Rw r0) _ _).trans ((Finset.prod_le_prod fun l _ => (nc_pow (isW_Rw r0) _ _).trans (pow_le_pow_left' (yb l) _)).trans ?_)
      simp only [← ENNReal.ofReal_pow (y0 _)]
      rw [← ENNReal.ofReal_prod_of_nonneg fun l _ => pow_nonneg (y0 l) _]
      exact ENNReal.ofReal_le_ofReal (prod_le_W hρ y y0 ys N))
    rw [Rw, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_le_ofReal_iff W0] at this
    exact this
  change _ * ENNReal.ofReal (W ρ (p.1 + p.2)) ≤ ENNReal.ofReal _
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← rK]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases R0.eq_or_lt with z | z
  · rw [← z, mul_zero]; exact W0
  · rw [← le_div_iff₀ z, xp]
    exact coeff_le_torus _ p fun b => (le_div_iff₀ z).mpr (tor b)

omit [Fintype ι] [DecidableEq ι] in
theorem count {κ : Type*} [Fintype κ] {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ < 1) :
    ∑' x : κ →₀ ℕ, ENNReal.ofReal (θ ^ ∑ i, x i) ≤ ENNReal.ofReal ((1 - θ)⁻¹ ^ Fintype.card κ) := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  set U := S.sup id
  calc _ = ∑ f ∈ S.image fun x : κ →₀ ℕ => (x : κ → ℕ), θ ^ ∑ i, f i := by
        rw [sum_image fun x _ y _ hxy => DFunLike.coe_injective hxy]
    _ ≤ ∑ f ∈ Fintype.piFinset fun i => range (U i + 1), θ ^ ∑ i, f i := by
        refine sum_le_sum_of_subset_of_nonneg (fun f hf => ?_) fun _ _ _ => by positivity
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hf
        rw [Fintype.mem_piFinset]
        intro i; rw [mem_range]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hx i)
    _ = ∏ i : κ, ∑ k ∈ range (U i + 1), θ ^ k := by
        rw [Finset.prod_univ_sum]; simp only [prod_pow_eq_pow_sum]
    _ ≤ ∏ _i : κ, (1 - θ)⁻¹ := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
        rw [← tsum_geometric_of_lt_one t0 t1]
        exact (summable_geometric_of_lt_one t0 t1).sum_le_tsum _ fun _ _ => by positivity
    _ = _ := by rw [prod_const, card_univ]

omit [DecidableEq ι] in
theorem Wb_scale {ρ θ : ℝ} (t0 : 0 ≤ θ) (x : ι ⊕ ι →₀ ℕ) : Wb (ρ * θ) x = Wb ρ x * ENNReal.ofReal (θ ^ ∑ i, x i) := by
  rw [Wb, Wb, mul_comm (ENNReal.ofReal (W _ _)), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have : deg ((Finsupp.sumFinsuppAddEquivProdFinsupp x).1 + (Finsupp.sumFinsuppAddEquivProdFinsupp x).2) = ∑ i, x i := by
    rw [deg_add, Fintype.sum_sum_type]; simp [deg]
  rw [W, W, mul_pow, this]; ring

/-- **Lemma 2 in n dimensions.** The powers of ζ are bounded on the ball of radius ρθ by the weights of the ball of
radius ρ, with the constant (1-θ)^{-2n}. -/
theorem lemma_two [Nonempty ι] (h : Adapted ζ e) {ρ θ : ℝ} (hρ : 0 < ρ) (hs : small ζ e ρ ≤ 1) (t0 : 0 ≤ θ) (t1 : θ < 1) (N : ι →₀ ℕ) :
    nc (Wb (ρ * θ)) (∏ l, ζ l ^ N l) ≤ ENNReal.ofReal ((1 - θ)⁻¹ ^ (2 * Fintype.card ι)) * Wn ρ N := by
  calc _ ≤ ∑' x : ι ⊕ ι →₀ ℕ, Wn ρ N * ENNReal.ofReal (θ ^ ∑ i, x i) := ENNReal.tsum_le_tsum fun x => by
        rw [Wb_scale t0, ← mul_assoc]; exact mul_le_mul' (zeta_coeff h hρ hs N x) le_rfl
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, mul_comm]
        refine mul_le_mul' ((count t0 t1).trans (le_of_eq ?_)) le_rfl
        rw [Fintype.card_sum, two_mul]
end Treschev.N
#print axioms Treschev.N.lemma_two
