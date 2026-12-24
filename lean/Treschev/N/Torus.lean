import Treschev.N.Pointwise
import Treschev.Trig
import Treschev.Averaging
/-! # n dimensions: restriction to tori -/
open Finset Real MvPowerSeries
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the exponent z^j w^k -/
noncomputable def jk (p : (ι →₀ ℕ) × (ι →₀ ℕ)) : ι ⊕ ι →₀ ℕ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm p
/-- phase of z^j w^k on the torus -/
noncomputable def phase (p : (ι →₀ ℕ) × (ι →₀ ℕ)) (b : ι → ℝ) : ℝ := ∑ i, ((p.1 i : ℝ) - p.2 i) * b i
/-- z_l = r_l e^{i b_l}, w_l = r_l e^{-i b_l}, as a series in r -/
noncomputable def T (b : ι → ℝ) : MvPowerSeries (ι ⊕ ι) ℂ →+* MvPowerSeries ι ℂ :=
  (rename (R := ℂ) (Sum.elim id id : ι ⊕ ι → ι)).toRingHom.comp
    (rescale (Sum.elim (fun i => Complex.exp (b i * Complex.I)) fun i => Complex.exp (-(b i * Complex.I))))

omit [Fintype ι] [DecidableEq ι] in
theorem fold_jk (x : ι ⊕ ι →₀ ℕ) : Finsupp.mapDomain (Sum.elim id id : ι ⊕ ι → ι) x =
    (Finsupp.sumFinsuppAddEquivProdFinsupp x).1 + (Finsupp.sumFinsuppAddEquivProdFinsupp x).2 := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, hf, hg, map_add]; simp only [Prod.fst_add, Prod.snd_add]; abel
  | single a n =>
    rw [Finsupp.mapDomain_single]
    ext i
    rcases a with a | a <;> simp [Finsupp.single_apply]

omit [DecidableEq ι] in
theorem scale_jk (b : ι → ℝ) (p : (ι →₀ ℕ) × (ι →₀ ℕ)) :
    ((jk p).prod fun s m => (Sum.elim (fun i => Complex.exp (b i * Complex.I)) (fun i => Complex.exp (-(b i * Complex.I))) s) ^ m) =
      Complex.exp (phase p b * Complex.I) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, jk, Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl,
    Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr, ← Complex.exp_nat_mul, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [← sum_add_distrib, phase]; push_cast; rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem coeff_T (b : ι → ℝ) (F : MvPowerSeries (ι ⊕ ι) ℂ) (N : ι →₀ ℕ) :
    coeff N (T b F) = ∑ p ∈ antidiagonal N, Complex.exp (phase p b * Complex.I) * coeff (jk p) F := by
  change coeff N (rename (Sum.elim id id : ι ⊕ ι → ι) (rescale _ F)) = _
  rw [coeff_rename]
  refine Finset.sum_nbij' (fun x => Finsupp.sumFinsuppAddEquivProdFinsupp x) (fun p => jk p) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [HasAntidiagonal.mem_antidiagonal, ← fold_jk]
    simpa using hx
  · intro p hp
    have : Finsupp.mapDomain (Sum.elim id id : ι ⊕ ι → ι) (jk p) = N := by
      rw [fold_jk, jk, AddEquiv.apply_symm_apply]; exact HasAntidiagonal.mem_antidiagonal.mp hp
    simpa using this
  · intro x _; simp [jk]
  · intro p _; simp [jk]
  · intro x _
    have e : jk (Finsupp.sumFinsuppAddEquivProdFinsupp x) = x := by simp [jk]
    rw [coeff_rescale, ← scale_jk, e]

omit [Fintype ι] in
theorem swap_sum (N : ι →₀ ℕ) (f : (ι →₀ ℕ) × (ι →₀ ℕ) → ℂ) :
    ∑ p ∈ antidiagonal N, f p.swap = ∑ p ∈ antidiagonal N, f p :=
  Finset.sum_nbij' Prod.swap Prod.swap (by simp [add_comm]) (by simp [add_comm]) (by simp) (by simp) (by simp)

theorem coeff_T_sym (b : ι → ℝ) (F : MvPowerSeries (ι ⊕ ι) ℂ) (hs : ∀ p, coeff (jk p.swap) F = coeff (jk p) F) (N : ι →₀ ℕ) :
    coeff N (T b F) = ∑ p ∈ antidiagonal N, (Real.cos (phase p b) : ℂ) * coeff (jk p) F := by
  have h := coeff_T b F N
  have h2 := h
  rw [← swap_sum] at h2
  have ph : ∀ p : (ι →₀ ℕ) × (ι →₀ ℕ), phase p.swap b = -phase p b := fun p => by
    simp only [phase, Prod.fst_swap, Prod.snd_swap, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
  have : (2 : ℂ) * coeff N (T b F) = 2 * ∑ p ∈ antidiagonal N, (Real.cos (phase p b) : ℂ) * coeff (jk p) F := by
    calc _ = coeff N (T b F) + coeff N (T b F) := two_mul _
      _ = _ := by
        nth_rw 1 [h]; rw [h2, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [ph, hs, Complex.ofReal_cos, Complex.cos]; push_cast; ring
  exact mul_left_cancel₀ two_ne_zero this

theorem abs_sin_sum (S : Finset ι) (u : ι → ℤ) (b : ι → ℝ) : |sin (∑ i ∈ S, (u i : ℝ) * b i)| ≤ ∑ i ∈ S, |(u i : ℝ)| * |sin (b i)| := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S h ih =>
    rw [sum_insert h, sum_insert h, sin_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (abs_sin_int _ _)
    · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans ih

theorem sin_dt (u : ι → ℤ) (κ : ι →₀ ℕ) (b : ι → ℝ) (h : ∀ i, |u i| ≤ κ i) :
    |sin (∑ i, (u i : ℝ) * b i)| ≤ dt κ fun i => |sin (b i)| :=
  (abs_sin_sum univ u b).trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast h i) (abs_nonneg _))

theorem dt_single (κ : ι →₀ ℕ) (l : ι) (σ : ι → ℝ) : dt (κ + Finsupp.single l 1) σ = dt κ σ + σ l := by
  have : dt (Finsupp.single l 1) σ = σ l := by
    unfold dt; rw [sum_eq_single l (fun j _ hj => by simp [hj.symm]) (by simp)]; simp
  rw [← this]; simp [dt, add_mul, sum_add_distrib]

theorem cos_diff (κ : ι →₀ ℕ) (l : ι) (p : (ι →₀ ℕ) × (ι →₀ ℕ)) (hp : p.1 + p.2 = 2 • κ + Finsupp.single l 1) (b : ι → ℝ) :
    |cos (phase p b) - cos (b l)| ≤
      2 * (dt κ (fun i => |sin (b i)|) * (dt κ (fun i => |sin (b i)|) + |sin (b l)|)) := by
  set δ : ι →₀ ℕ := Finsupp.single l 1
  have hi : ∀ i, p.1 i + p.2 i = 2 * κ i + δ i := fun i => by simpa using DFunLike.congr_fun hp i
  have δb : ∑ i, (δ i : ℝ) * b i = b l := by
    rw [sum_eq_single l (fun j _ hj => by simp [δ, hj.symm]) (by simp)]; simp [δ]
  have A : (phase p b + b l) / 2 = ∑ i, (((p.1 i : ℤ) - κ i : ℤ) : ℝ) * b i := by
    rw [← δb, phase, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    have : (p.2 i : ℝ) = 2 * κ i + δ i - p.1 i := by have := hi i; rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast this
    rw [this]; push_cast; ring
  have B : (phase p b - b l) / 2 = ∑ i, (((p.1 i : ℤ) - κ i - δ i : ℤ) : ℝ) * b i := by
    rw [← δb, phase, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    have : (p.2 i : ℝ) = 2 * κ i + δ i - p.1 i := by have := hi i; rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast this
    rw [this]; push_cast; ring
  rw [cos_sub_cos, A, B, abs_mul, abs_mul, abs_neg, abs_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have d0 := dt_nonneg κ (σ := fun i => |sin (b i)|) fun i => abs_nonneg _
  have dl : ∀ i, i ≠ l → δ i = 0 := fun i h => by simp [δ, h.symm]
  have d1 : δ l = 1 := by simp [δ]
  by_cases h : κ l + 1 ≤ p.1 l
  · have a := sin_dt (fun i => (p.1 i : ℤ) - κ i) (κ + δ) b fun i => by
      have := hi i; simp only [Finsupp.add_apply]; push_cast; rw [abs_le]
      by_cases hl : i = l
      · subst hl; omega
      · have := dl i hl; omega
    have c := sin_dt (fun i => (p.1 i : ℤ) - κ i - δ i) κ b fun i => by
      have := hi i; rw [abs_le]
      by_cases hl : i = l
      · subst hl; omega
      · have := dl i hl; omega
    rw [dt_single] at a
    rw [mul_comm (dt _ _)]
    exact mul_le_mul a c (abs_nonneg _) (add_nonneg d0 (abs_nonneg _))
  · have a := sin_dt (fun i => (p.1 i : ℤ) - κ i) κ b fun i => by
      have := hi i; rw [abs_le]
      by_cases hl : i = l
      · subst hl; omega
      · have := dl i hl; omega
    have c := sin_dt (fun i => (p.1 i : ℤ) - κ i - δ i) (κ + δ) b fun i => by
      have := hi i; simp only [Finsupp.add_apply]; push_cast; rw [abs_le]
      by_cases hl : i = l
      · subst hl; omega
      · have := dl i hl; omega
    rw [dt_single] at c
    exact mul_le_mul a c (abs_nonneg _) d0

theorem cos_diff_even (κ : ι →₀ ℕ) (p : (ι →₀ ℕ) × (ι →₀ ℕ)) (hp : p.1 + p.2 = 2 • κ) (b : ι → ℝ) :
    |cos (phase p b) - 1| ≤ 2 * dt κ (fun i => |sin (b i)|) ^ 2 := by
  have hi : ∀ i, p.1 i + p.2 i = 2 * κ i := fun i => by simpa using DFunLike.congr_fun hp i
  have A : phase p b = 2 * ∑ i, (((p.1 i : ℤ) - κ i : ℤ) : ℝ) * b i := by
    rw [phase, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have : (p.2 i : ℝ) = 2 * κ i - p.1 i := by have := hi i; rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast this
    rw [this]; push_cast; ring
  have a := sin_dt (fun i => (p.1 i : ℤ) - κ i) κ b fun i => by have := hi i; rw [abs_le]; omega
  rw [A, cos_two_mul, cos_sq', show ∀ x : ℝ, 2 * (1 - x) - 1 - 1 = -(2 * x) by intro x; ring, abs_neg, abs_mul, abs_two, abs_pow]
  gcongr

/-- the structural hypotheses of the averaging lemma in n dimensions -/
structure Adapted (ζ : ι → MvPowerSeries (ι ⊕ ι) ℂ) (e : MvPowerSeries (ι ⊕ ι) ℂ) : Prop where
  z_sym : ∀ l p, coeff (jk p.swap) (ζ l) = coeff (jk p) (ζ l)
  z_par : ∀ l N, (∀ κ : ι →₀ ℕ, N ≠ 2 • κ + Finsupp.single l 1) → ∀ p ∈ antidiagonal N, coeff (jk p) (ζ l) = 0
  z_diag : ∀ l N, ∑ p ∈ antidiagonal N, coeff (jk p) (ζ l) = if N = Finsupp.single l 1 then 1 else 0
  e_sym : ∀ p, coeff (jk p.swap) e = coeff (jk p) e
  e_par : ∀ N, (∀ κ : ι →₀ ℕ, N ≠ 2 • κ) → ∀ p ∈ antidiagonal N, coeff (jk p) e = 0
  e_diag : ∀ N, ∑ p ∈ antidiagonal N, coeff (jk p) e = if N = 0 then 1 else 0

variable (ζ : ι → MvPowerSeries (ι ⊕ ι) ℂ) (e : MvPowerSeries (ι ⊕ ι) ℂ)
/-- size of the coefficients of ζ and e of total multidegree 2κ+e_l, resp. 2κ -/
noncomputable def sz (κ : ι →₀ ℕ) : ℝ :=
  2 * (∑ l, ∑ p ∈ antidiagonal (2 • κ + Finsupp.single l 1), ‖coeff (jk p) (ζ l)‖ + ∑ p ∈ antidiagonal (2 • κ), ‖coeff (jk p) e‖)
/-- ζ_l = r_l X_l(r²) on the torus -/
noncomputable def Xc (b : ι → ℝ) (l : ι) : MvPowerSeries ι ℂ := fun κ => coeff (2 • κ + Finsupp.single l 1) (T b (ζ l))
noncomputable def Ec (b : ι → ℝ) : MvPowerSeries ι ℂ := fun κ => coeff (2 • κ) (T b e)
theorem coeff_Xc (b l) (κ : ι →₀ ℕ) : coeff κ (Xc ζ b l) = coeff (2 • κ + Finsupp.single l 1) (T b (ζ l)) := rfl
theorem coeff_Ec (b) (κ : ι →₀ ℕ) : coeff κ (Ec e b) = coeff (2 • κ) (T b e) := rfl
theorem sz_nonneg (κ : ι →₀ ℕ) : 0 ≤ sz ζ e κ := by unfold sz; positivity
variable {ζ e}

theorem X_eq (h : Adapted ζ e) (b : ι → ℝ) (l : ι) (κ : ι →₀ ℕ) :
    coeff κ (Xc ζ b l) = ∑ p ∈ antidiagonal (2 • κ + Finsupp.single l 1), ((cos (phase p b) - cos (b l) : ℝ) : ℂ) * coeff (jk p) (ζ l) +
      (if κ = 0 then (cos (b l) : ℂ) else 0) := by
  rw [coeff_Xc, coeff_T_sym b _ (h.z_sym l)]
  have d := congrArg (fun x : ℂ => (Real.cos (b l) : ℂ) * x) (h.z_diag l (2 • κ + Finsupp.single l 1))
  have e0 : (2 • κ + Finsupp.single l 1 = Finsupp.single l 1) ↔ κ = 0 := by simp
  simp only [e0, mul_sum] at d
  rw [show (if κ = 0 then (cos (b l) : ℂ) else 0) = (Real.cos (b l) : ℂ) * (if κ = 0 then 1 else 0) by split_ifs <;> simp, ← d, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by push_cast; ring

theorem X_diff (h : Adapted ζ e) (b : ι → ℝ) (l : ι) (κ : ι →₀ ℕ) :
    ‖∑ p ∈ antidiagonal (2 • κ + Finsupp.single l 1), ((cos (phase p b) - cos (b l) : ℝ) : ℂ) * coeff (jk p) (ζ l)‖ ≤
      sz ζ e κ * (dt κ (fun i => |sin (b i)|) * (dt κ (fun i => |sin (b i)|) + |sin (b l)|)) := by
  have d0 := dt_nonneg κ (σ := fun i => |sin (b i)|) fun i => abs_nonneg _
  have D : 0 ≤ dt κ (fun i => |sin (b i)|) * (dt κ (fun i => |sin (b i)|) + |sin (b l)|) := by positivity
  calc _ ≤ ∑ p ∈ antidiagonal (2 • κ + Finsupp.single l 1),
        (2 * (dt κ (fun i => |sin (b i)|) * (dt κ (fun i => |sin (b i)|) + |sin (b l)|))) * ‖coeff (jk p) (ζ l)‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (cos_diff κ l p (HasAntidiagonal.mem_antidiagonal.mp hp) b) (norm_nonneg _)
    _ = (2 * ∑ p ∈ antidiagonal (2 • κ + Finsupp.single l 1), ‖coeff (jk p) (ζ l)‖) *
        (dt κ (fun i => |sin (b i)|) * (dt κ (fun i => |sin (b i)|) + |sin (b l)|)) := by rw [← mul_sum]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ D
        unfold sz
        have := single_le_sum (f := fun l => ∑ p ∈ antidiagonal (2 • κ + Finsupp.single l 1), ‖coeff (jk p) (ζ l)‖)
          (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ l)
        have : 0 ≤ ∑ p ∈ antidiagonal (2 • κ), ‖coeff (jk p) e‖ := sum_nonneg fun _ _ => norm_nonneg _
        linarith

theorem X_bound (h : Adapted ζ e) (b : ι → ℝ) (l : ι) (κ : ι →₀ ℕ) (hκ : κ ≠ 0) :
    ‖coeff κ (Xc ζ b l)‖ ≤ sz ζ e κ * (dt κ (fun i => |sin (b i)|) * (dt κ (fun i => |sin (b i)|) + |sin (b l)|)) := by
  rw [X_eq h]; simp only [hκ, ite_false, add_zero]; exact X_diff h b l κ

theorem X_zero (h : Adapted ζ e) (b : ι → ℝ) (l : ι) : coeff 0 (Xc ζ b l) = (cos (b l) : ℂ) := by
  have := X_diff h b l 0
  rw [show dt (0 : ι →₀ ℕ) (fun i => |sin (b i)|) = 0 by simp [dt], zero_mul, mul_zero, norm_le_zero_iff] at this
  rw [X_eq h, this]; simp

theorem X_zero_norm (h : Adapted ζ e) (b : ι → ℝ) (l : ι) :
    ‖coeff 0 (Xc ζ b l)‖ ≤ exp (-(|sin (b l)| ^ 2 / 2)) := by
  rw [X_zero h, Complex.norm_real, sq_abs]
  have := add_one_le_exp (-(sin (b l) ^ 2 / 2))
  exact (abs_cos_le _).trans (by linarith)

theorem E_eq (h : Adapted ζ e) (b : ι → ℝ) (κ : ι →₀ ℕ) :
    coeff κ (Ec e b) = ∑ p ∈ antidiagonal (2 • κ), ((cos (phase p b) - 1 : ℝ) : ℂ) * coeff (jk p) e + (if κ = 0 then 1 else 0) := by
  rw [coeff_Ec, coeff_T_sym b _ h.e_sym]
  have d := h.e_diag (2 • κ)
  have e0 : (2 • κ = 0) ↔ κ = 0 := by simp
  simp only [e0] at d
  rw [← d, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by push_cast; ring

theorem E_diff (b : ι → ℝ) (κ : ι →₀ ℕ) :
    ‖∑ p ∈ antidiagonal (2 • κ), ((cos (phase p b) - 1 : ℝ) : ℂ) * coeff (jk p) e‖ ≤
      sz ζ e κ * dt κ (fun i => |sin (b i)|) ^ 2 := by
  calc _ ≤ ∑ p ∈ antidiagonal (2 • κ), (2 * dt κ (fun i => |sin (b i)|) ^ 2) * ‖coeff (jk p) e‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (cos_diff_even κ p (HasAntidiagonal.mem_antidiagonal.mp hp) b) (norm_nonneg _)
    _ = (2 * ∑ p ∈ antidiagonal (2 • κ), ‖coeff (jk p) e‖) * (dt κ (fun i => |sin (b i)|) ^ 2) := by rw [← mul_sum]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        unfold sz
        have : 0 ≤ ∑ l, ∑ p ∈ antidiagonal (2 • κ + Finsupp.single l 1), ‖coeff (jk p) (ζ l)‖ :=
          sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
        linarith

theorem E_bound (h : Adapted ζ e) (b : ι → ℝ) (κ : ι →₀ ℕ) (hκ : κ ≠ 0) :
    ‖coeff κ (Ec e b)‖ ≤ sz ζ e κ * dt κ (fun i => |sin (b i)|) ^ 2 := by
  rw [E_eq h]; simp only [hκ, ite_false, add_zero]; exact E_diff b κ

theorem E_zero (h : Adapted ζ e) (b : ι → ℝ) : coeff 0 (Ec e b) = 1 := by
  have := E_diff (ζ := ζ) (e := e) b 0
  rw [show dt (0 : ι →₀ ℕ) (fun i => |sin (b i)|) = 0 by simp [dt], zero_pow two_ne_zero, mul_zero, norm_le_zero_iff] at this
  rw [E_eq h, this]; simp

/-- r ↦ r² -/
noncomputable def Sq : MvPowerSeries ι ℂ →ₐ[ℂ] MvPowerSeries ι ℂ := expand 2 two_ne_zero

theorem Sq_odd (G : MvPowerSeries ι ℂ) (N : ι →₀ ℕ) (h : ∀ κ : ι →₀ ℕ, N ≠ 2 • κ) : coeff N (Sq G) = 0 := by
  by_contra hc
  have : ∀ i, 2 ∣ N i := fun i => by
    by_contra hi; exact hc (coeff_expand_of_not_dvd 2 two_ne_zero G hi)
  refine h (N.mapRange (· / 2) rfl) ?_
  ext i; have := this i; simp; omega

theorem T_e (h : Adapted ζ e) (b : ι → ℝ) : T b e = Sq (Ec e b) := by
  ext N
  by_cases hN : ∃ κ : ι →₀ ℕ, N = 2 • κ
  · obtain ⟨κ, rfl⟩ := hN; rw [Sq, coeff_expand_smul, coeff_Ec]
  · push Not at hN
    rw [Sq_odd _ _ hN, coeff_T]
    exact sum_eq_zero fun p hp => by rw [h.e_par N hN p hp, mul_zero]

theorem T_z (h : Adapted ζ e) (b : ι → ℝ) (l : ι) : T b (ζ l) = monomial (Finsupp.single l 1) 1 * Sq (Xc ζ b l) := by
  ext N
  rw [coeff_monomial_mul]
  by_cases hN : ∃ κ : ι →₀ ℕ, N = 2 • κ + Finsupp.single l 1
  · obtain ⟨κ, rfl⟩ := hN
    simp only [le_add_iff_nonneg_left, zero_le, ite_true, add_tsub_cancel_right, one_mul]
    rw [Sq, coeff_expand_smul, coeff_Xc]
  · push Not at hN
    have : coeff N (T b (ζ l)) = 0 := by
      rw [coeff_T]; exact sum_eq_zero fun p hp => by rw [h.z_par l N hN p hp, mul_zero]
    rw [this]; split_ifs with hl
    · rw [Sq_odd _ _ fun κ hκ => hN κ (by rw [← hκ, tsub_add_cancel_of_le hl]), mul_zero]
    · rfl

/-- ζ^{2s} e -/
noncomputable def zpow (ζ : ι → MvPowerSeries (ι ⊕ ι) ℂ) (e : MvPowerSeries (ι ⊕ ι) ℂ) (s : ι →₀ ℕ) : MvPowerSeries (ι ⊕ ι) ℂ :=
  (∏ l, ζ l ^ (2 * s l)) * e

theorem coeff_T_zpow (h : Adapted ζ e) (b : ι → ℝ) (s t : ι →₀ ℕ) :
    coeff (2 • t) (T b (zpow ζ e s)) = if s ≤ t then coeff (t - s) ((∏ l, Xc ζ b l ^ (2 * s l)) * Ec e b) else 0 := by
  have m : ∏ l, (monomial (Finsupp.single l 1) (1 : ℂ)) ^ (2 * s l) = monomial (2 • s) 1 := by
    simp only [monomial_pow, one_pow]
    rw [← Finsupp.univ_sum_single (2 • s)]
    have : ∀ S : Finset ι, ∏ l ∈ S, monomial ((2 * s l) • Finsupp.single l 1) (1 : ℂ) = monomial (∑ l ∈ S, Finsupp.single l ((2 • s) l)) 1 := fun S => by
      induction S using Finset.induction_on with
      | empty => first | rfl | simp
      | insert a S ha ih => rw [prod_insert ha, sum_insert ha, ih, monomial_mul_monomial]; simp
    exact this univ
  have : T b (zpow ζ e s) = monomial (2 • s) 1 * Sq ((∏ l, Xc ζ b l ^ (2 * s l)) * Ec e b) := by
    rw [zpow, map_mul, map_prod, T_e h, map_mul, map_prod, ← m, ← mul_assoc, ← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun l _ => by rw [map_pow, T_z h, mul_pow, map_pow]
  rw [this, coeff_monomial_mul, one_mul]
  have le : 2 • s ≤ 2 • t ↔ s ≤ t := by
    simp only [Finsupp.le_def, Finsupp.smul_apply, smul_eq_mul]
    exact forall_congr' fun i => by constructor <;> intro h <;> omega
  simp only [le]
  split_ifs with hs
  · rw [show 2 • t - 2 • s = 2 • (t - s) by ext i; simp; omega, Sq, coeff_expand_smul]
  · rfl
end Treschev.N
