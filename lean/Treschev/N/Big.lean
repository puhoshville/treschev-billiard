import Treschev.N.Frame
/-! # n dimensions: polynomial bounds in 1/δ, orders of series, perturbation of the smallness parameter -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N

/-- f(δ) ≤ C δ^{-m} on (0,1] -/
def Big (f : ℝ → ℝ≥0∞) : Prop := ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ m : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → f δ ≤ C * ENNReal.ofReal δ⁻¹ ^ m
theorem one_le_X {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : 1 ≤ ENNReal.ofReal δ⁻¹ := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal ((one_le_inv₀ h0).mpr h1)
theorem Big.const {c : ℝ≥0∞} (h : c ≠ ⊤) : Big fun _ => c := ⟨c, h, 0, fun δ _ _ => by simp⟩
theorem Big.X : Big fun δ => ENNReal.ofReal δ⁻¹ := ⟨1, ENNReal.one_ne_top, 1, fun δ _ _ => by simp⟩
theorem Big.mono {f g : ℝ → ℝ≥0∞} (hg : Big g) (h : ∀ δ, 0 < δ → δ ≤ 1 → f δ ≤ g δ) : Big f := by
  obtain ⟨C, hC, m, b⟩ := hg; exact ⟨C, hC, m, fun δ h0 h1 => (h δ h0 h1).trans (b δ h0 h1)⟩
theorem Big.mul {f g : ℝ → ℝ≥0∞} (hf : Big f) (hg : Big g) : Big fun δ => f δ * g δ := by
  obtain ⟨C, hC, m, b⟩ := hf
  obtain ⟨C', hC', m', b'⟩ := hg
  refine ⟨C * C', ENNReal.mul_ne_top hC hC', m + m', fun δ h0 h1 => (mul_le_mul' (b δ h0 h1) (b' δ h0 h1)).trans (le_of_eq ?_)⟩
  rw [pow_add]; ring
theorem Big.add {f g : ℝ → ℝ≥0∞} (hf : Big f) (hg : Big g) : Big fun δ => f δ + g δ := by
  obtain ⟨C, hC, m, b⟩ := hf
  obtain ⟨C', hC', m', b'⟩ := hg
  refine ⟨C + C', ENNReal.add_ne_top.mpr ⟨hC, hC'⟩, m + m', fun δ h0 h1 => ?_⟩
  have x := one_le_X h0 h1
  rw [add_mul]
  exact add_le_add ((b δ h0 h1).trans (mul_le_mul' le_rfl (pow_le_pow_right' x (Nat.le_add_right _ _))))
    ((b' δ h0 h1).trans (mul_le_mul' le_rfl (pow_le_pow_right' x (Nat.le_add_left _ _))))
theorem Big.pow {f : ℝ → ℝ≥0∞} (hf : Big f) (k : ℕ) : Big fun δ => f δ ^ k := by
  induction k with
  | zero => simp only [pow_zero]; exact Big.const ENNReal.one_ne_top
  | succ k ih => simp only [pow_succ]; exact ih.mul hf
theorem Big.fin {f : ℝ → ℝ≥0∞} (hf : Big f) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : f δ ≠ ⊤ := by
  obtain ⟨C, hC, m, b⟩ := hf
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (b δ h0 h1)
/-- one common pair of constants -/
theorem Big.real {f : ℝ → ℝ≥0∞} (hf : Big f) : ∃ C : ℝ, 1 ≤ C ∧ ∃ m : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → f δ ≤ ENNReal.ofReal (C * δ⁻¹ ^ m) := by
  obtain ⟨C, hC, m, b⟩ := hf
  refine ⟨C.toReal + 1, by have := ENNReal.toReal_nonneg (a := C); linarith, m, fun δ h0 h1 => (b δ h0 h1).trans ?_⟩
  have x0 : 0 ≤ δ⁻¹ := (inv_pos.mpr h0).le
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow x0]
  refine mul_le_mul' ?_ le_rfl
  calc C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hC).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-! ### Orders -/
section order
variable {β κ ι : Type*}
theorem Eqn.D {n : ℕ} {a b : Ser β} (h : Eqn (n + 1) a b) (i : β) : Eqn n (D i a) (D i b) := fun p hp => by
  rw [coeff_D, coeff_D, h _ (by rw [map_add, Finsupp.degree_single]; omega)]
theorem Eqn.const {n : ℕ} {a b : Ser β} (h : Eqn (n + 1) a b) : constantCoeff a = constantCoeff b := by
  have := h 0 (by simp)
  rwa [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at this
theorem Eqn.neg {n : ℕ} {a b : Ser β} (h : Eqn n a b) : Eqn n (-a) (-b) := fun p hp => by rw [map_neg, map_neg, h p hp]
theorem Eqn.rescale {n : ℕ} {a b : Ser β} (h : Eqn n a b) (v : β → ℂ) : Eqn n (MvPowerSeries.rescale v a) (MvPowerSeries.rescale v b) := fun p hp => by
  rw [coeff_rescale, coeff_rescale, h p hp]
theorem Eqn.inv {n : ℕ} {a b : Ser β} (h : Eqn n a b) (ha : constantCoeff a ≠ 0) (hb : constantCoeff b ≠ 0) : Eqn n a⁻¹ b⁻¹ := by
  have e : a⁻¹ - b⁻¹ = a⁻¹ * b⁻¹ * (b - a) := by
    have h1 := MvPowerSeries.inv_mul_cancel a ha
    have h2 := MvPowerSeries.inv_mul_cancel b hb
    linear_combination (-a⁻¹) * h2 + b⁻¹ * h1
  have k : Eqn n (a⁻¹ - b⁻¹) 0 := by
    rw [e]
    have := (Eqn.refl n (a⁻¹ * b⁻¹)).mul (h.symm.sub (Eqn.refl n a))
    rwa [sub_self, mul_zero] at this
  have := k.add (Eqn.refl n b⁻¹)
  rwa [sub_add_cancel, zero_add] at this
variable [Fintype ι]
theorem Eqn.subst_left {n : ℕ} {a b : ι → Ser β} (ha : HasSubst a) (hb : HasSubst b) (h : ∀ i, Eqn n (a i) (b i)) (F : Ser ι) :
    Eqn n (subst a F) (subst b F) := fun p hp => by
  obtain ⟨A, hA⟩ := ((Loc.sb ha).sub (Loc.sb hb)).coeff_eq p
  have := hA F
  rw [LinearMap.sub_apply, sb_apply, sb_apply, map_sub] at this
  rw [← sub_eq_zero, this]
  refine sum_eq_zero fun N _ => ?_
  rw [LinearMap.sub_apply, map_sub, sb_mono, sb_mono, Eqn.prod (fun i _ => (h i).pow (N i)) p hp, sub_self, mul_zero]
theorem Eqn.subst_right [DecidableEq ι] {n : ℕ} {a : ι → Ser β} (a0 : ∀ i, constantCoeff (a i) = 0) {F G : Ser ι} (h : Eqn n F G) :
    Eqn n (subst a F) (subst a G) := fun p hp => by
  have ha := hasSubst_of_constantCoeff_zero a0
  obtain ⟨A, hA⟩ := (Loc.sb ha).coeff_eq p
  rw [← sb_apply ha, ← sb_apply ha, hA, hA]
  refine sum_congr rfl fun N _ => ?_
  by_cases hN : N.degree < n
  · rw [h N hN]
  · rw [sb_mono, ord_prod a0 N.degree N rfl p (by omega), map_zero, mul_zero, mul_zero]
variable {α : Type*}
theorem Eqn.GG {n : ℕ} {y y' u u' : ι → Ser α} (h1 : ∀ i, constantCoeff (y i) = 0) (h2 : ∀ i, constantCoeff (y' i) = 0) (h3 : ∀ i, constantCoeff (u i) = 0)
    (h4 : ∀ i, constantCoeff (u' i) = 0) (e : ∀ i, Eqn n (y i) (u i)) (e' : ∀ i, Eqn n (y' i) (u' i)) : Eqn n (GG y y') (GG u u') :=
  (Eqn.subst_left (hasSubst_of_constantCoeff_zero h1) (hasSubst_of_constantCoeff_zero h3) e _).add
    (Eqn.subst_left (hasSubst_of_constantCoeff_zero h2) (hasSubst_of_constantCoeff_zero h4) e' _)
theorem Eqn.mm {n : ℕ} {y y' u u' : ι → Ser α} (h1 : ∀ i, constantCoeff (y i) = 0) (h2 : ∀ i, constantCoeff (y' i) = 0) (h3 : ∀ i, constantCoeff (u i) = 0)
    (h4 : ∀ i, constantCoeff (u' i) = 0) (e : ∀ i, Eqn n (y i) (u i)) (e' : ∀ i, Eqn n (y' i) (u' i)) (l : ι) : Eqn n (mm y y' l) (mm u u' l) :=
  ((e l).add (e' l)).mul ((Eqn.GG h1 h2 h3 h4 e e').inv (by rw [GG_zero h1 h2]; norm_num) (by rw [GG_zero h3 h4]; norm_num))
theorem Eqn.SF [DecidableEq ι] {n : ℕ} {F G : Ser ι} (h : Eqn n F G) : Eqn n (SF F) (SF G) :=
  (Eqn.refl _ _).mul (h.subst_right (mm_zero (X0 _) (X0 _)))
end order

/-! ### The smallness parameter -/
section small
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem dbl (κ : ι →₀ ℕ) : 2 • κ = κ + κ := two_nsmul κ

theorem w_dbl (κ : ι →₀ ℕ) : √(w (2 • κ)) = w κ := by
  have := ball_eq 1 κ
  rw [W, one_pow, one_pow, one_mul, mul_one, ← dbl] at this; exact this
theorem w_add_single (κ : ι →₀ ℕ) (l : ι) : w κ ≤ √(Real.exp 1 * (2 * deg κ + 1)) * √(w (2 • κ + Finsupp.single l 1)) := by
  rw [← w_dbl, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have := w_remove (2 • κ) l
  have d : (deg (2 • κ) : ℝ) = 2 * deg κ := by rw [dbl, deg_add]; push_cast; ring
  rw [d] at this
  have w0 := (w_pos (2 • κ)).le
  have n0 : (0 : ℝ) ≤ ((2 • κ) l : ℕ) := Nat.cast_nonneg _
  have : (1 : ℝ) * w (2 • κ) ≤ (((2 • κ) l : ℕ) + 1 : ℝ) * w (2 • κ) := mul_le_mul_of_nonneg_right (by linarith) w0
  linarith

omit [DecidableEq ι] in
/-- the polynomial factors are absorbed by the loss of radius -/
theorem poly_loss {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ < 1) (κ : ι →₀ ℕ) :
    (deg κ : ℝ) ^ 2 * √(Real.exp 1 * (2 * deg κ + 1)) * (∏ i, √(1 + 4 * (κ i : ℝ))) * (θ ^ (Fintype.card ι + 3)) ^ (2 * deg κ) ≤ 8 * (4 * (2 / (1 - θ))) ^ (Fintype.card ι + 3) := by
  set k := deg κ
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have ex : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
  have s1 : √(Real.exp 1 * (2 * k + 1)) ≤ 4 * (2 * k + 1) := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [mul_nonneg k0 k0, mul_le_mul_of_nonneg_right ex (by positivity : (0 : ℝ) ≤ 2 * k + 1)]
  have s2 : ∏ i, √(1 + 4 * (κ i : ℝ)) ≤ (1 + 4 * (k : ℝ)) ^ Fintype.card ι := by
    rw [← card_univ, ← prod_const]
    refine Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _) fun i _ => ?_
    have a : (κ i : ℝ) ≤ k := by exact_mod_cast le_deg κ i
    have b : (0 : ℝ) ≤ κ i := Nat.cast_nonneg _
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have g := lin_geo t0 t1 k
  have a0 : 0 ≤ θ ^ k := pow_nonneg t0 _
  have a1 : θ ^ k ≤ 1 := pow_le_one₀ t0 t1.le
  have p0 : 0 ≤ ∏ i, √(1 + 4 * (κ i : ℝ)) := prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have e : (θ ^ (Fintype.card ι + 3)) ^ (2 * k) ≤ (θ ^ k) ^ (Fintype.card ι + 3) := by
    rw [← pow_mul, ← pow_mul]; exact pow_le_pow_of_le_one t0 t1.le (by nlinarith [Nat.zero_le ((Fintype.card ι + 3) * k)])
  calc _ ≤ (1 + 4 * (k : ℝ)) ^ 2 * (8 * (1 + 4 * (k : ℝ))) * (1 + 4 * (k : ℝ)) ^ Fintype.card ι * (θ ^ k) ^ (Fintype.card ι + 3) := by
        have k1 : (k : ℝ) ^ 2 ≤ (1 + 4 * (k : ℝ)) ^ 2 := by gcongr; linarith
        have k2 : √(Real.exp 1 * (2 * k + 1)) ≤ 8 * (1 + 4 * (k : ℝ)) := by linarith
        gcongr
    _ = 8 * ((1 + 4 * (k : ℝ)) * θ ^ k) ^ (Fintype.card ι + 3) := by rw [mul_pow, pow_add (1 + 4 * (k : ℝ))]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by norm_num)
        nlinarith

/-- the loss factor -/
noncomputable def sl (ι : Type*) [Fintype ι] (θ : ℝ) : ℝ := 144 * (Fintype.card ι : ℝ) ^ 2 * (Real.exp 1 ^ 2 * (2 * (8 * (4 * (2 / (1 - θ))) ^ (Fintype.card ι + 3))))

/-- **Perturbation of the smallness parameter.** -/
theorem small_pert {ζ ζ' : ι → Ser (ι ⊕ ι)} {e e' : Ser (ι ⊕ ι)} {ρ θ : ℝ} (hρ : 0 < ρ) (ρ1 : ρ ≤ 1) (t0 : 0 ≤ θ) (t1 : θ < 1) :
    small ζ' e' (ρ * θ ^ (Fintype.card ι + 3)) ≤ small ζ e ρ + ENNReal.ofReal (sl ι θ * ρ⁻¹) * (∑ l, nc (Wb ρ) (ζ' l - ζ l) + nc (Wb ρ) (e' - e)) := by
  classical
  set τ := θ ^ (Fintype.card ι + 3)
  have τ0 : 0 ≤ τ := pow_nonneg t0 _
  have τ1 : τ ≤ 1 := pow_le_one₀ t0 t1.le
  have d1 : 0 < 1 - θ := by linarith
  -- the part of the norms in multidegree 2κ(+1)
  let q : (ι →₀ ℕ) → ℝ≥0∞ := fun κ => ∑ l, ∑ p ∈ antidiagonal (2 • κ + Finsupp.single l 1), ‖coeff (jk p) (ζ' l - ζ l)‖ₑ * Wb ρ (jk p) +
    ∑ p ∈ antidiagonal (2 • κ), ‖coeff (jk p) (e' - e)‖ₑ * Wb ρ (jk p)
  have tot : ∀ (F : Ser (ι ⊕ ι)) (f : (ι →₀ ℕ) → (ι →₀ ℕ)), Function.Injective f → ∑' κ, ∑ p ∈ antidiagonal (f κ), ‖coeff (jk p) F‖ₑ * Wb ρ (jk p) ≤ nc (Wb ρ) F := fun F f hf => by
    refine (ENNReal.tsum_comp_le_tsum_of_injective hf fun N => ∑ p ∈ antidiagonal N, ‖coeff (jk p) F‖ₑ * Wb ρ (jk p)).trans ?_
    rw [tsum_antidiagonal fun p => ‖coeff (jk p) F‖ₑ * Wb ρ (jk p)]
    exact ENNReal.tsum_comp_le_tsum_of_injective (fun a b h => jk_inj.mp h) fun N => ‖coeff N F‖ₑ * Wb ρ N
  have i2 : Function.Injective fun κ : ι →₀ ℕ => 2 • κ := fun a b hab => by
    ext i; have := DFunLike.congr_fun hab i; simpa using this
  have hq : ∑' κ, q κ ≤ ∑ l, nc (Wb ρ) (ζ' l - ζ l) + nc (Wb ρ) (e' - e) := by
    rw [ENNReal.tsum_add, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    exact add_le_add (sum_le_sum fun l _ => tot _ _ fun a b h => i2 (add_right_cancel h)) (tot _ _ i2)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul' le_rfl hq))
  rw [small, small, Nw, Nw, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun κ => ?_
  simp only [coeff_apply]
  -- pointwise
  let A : ℝ := ∑ l, ∑ p ∈ antidiagonal (2 • κ + Finsupp.single l 1), ‖coeff (jk p) (ζ' l - ζ l)‖ + ∑ p ∈ antidiagonal (2 • κ), ‖coeff (jk p) (e' - e)‖
  have A0 : 0 ≤ A := by positivity
  have hsz : sz ζ' e' κ ≤ sz ζ e κ + 2 * A := by
    have t : ∀ (F F' : Ser (ι ⊕ ι)) N, ∑ p ∈ antidiagonal N, ‖coeff (jk p) F'‖ ≤ ∑ p ∈ antidiagonal N, ‖coeff (jk p) F‖ + ∑ p ∈ antidiagonal N, ‖coeff (jk p) (F' - F)‖ := fun F F' N => by
      rw [← sum_add_distrib]; refine sum_le_sum fun p _ => ?_
      rw [map_sub]; have := norm_add_le (coeff (jk p) F) (coeff (jk p) F' - coeff (jk p) F); rwa [add_sub_cancel] at this
    have a := sum_le_sum fun l (_ : l ∈ univ) => t (ζ l) (ζ' l) (2 • κ + Finsupp.single l 1)
    rw [sum_add_distrib] at a
    have b := t e e' (2 • κ)
    unfold sz; simp only [A]; linarith
  have wt0 : 0 ≤ Wt ρ κ := by unfold Wt; positivity
  have w0 := (w_pos κ).le
  have wtθ : Wt (ρ * τ) κ = Wt ρ κ * τ ^ (2 * deg κ) := by unfold Wt; rw [mul_pow]; ring
  have wtle : Wt (ρ * τ) κ ≤ Wt ρ κ := by rw [wtθ]; exact mul_le_of_le_one_right wt0 (pow_le_one₀ τ0 τ1)
  have wt1 : 0 ≤ Wt (ρ * τ) κ := by unfold Wt; positivity
  set c := 144 * (Fintype.card ι : ℝ) ^ 2
  have c0 : 0 ≤ c := by positivity
  have sz0 : 0 ≤ sz ζ e κ := by unfold sz; positivity
  have step1 : Dser (sz ζ' e') κ * ENNReal.ofReal (Wt (ρ * τ) κ) ≤ Dser (sz ζ e) κ * ENNReal.ofReal (Wt ρ κ) +
      ENNReal.ofReal (c * ((Real.exp 1 * deg κ) ^ 2 * w κ * (2 * A)) * Wt (ρ * τ) κ) := by
    unfold Dser
    rw [← ENNReal.ofReal_mul (by unfold sz; positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ c * ((Real.exp 1 * deg κ) ^ 2 * w κ * (sz ζ e κ + 2 * A)) * Wt (ρ * τ) κ := by gcongr
      _ = c * ((Real.exp 1 * deg κ) ^ 2 * w κ * sz ζ e κ) * Wt (ρ * τ) κ + c * ((Real.exp 1 * deg κ) ^ 2 * w κ * (2 * A)) * Wt (ρ * τ) κ := by ring
      _ ≤ _ := by gcongr
  refine step1.trans (add_le_add le_rfl ?_)
  -- A in terms of q
  let A' : ℝ := ∑ l, ∑ p ∈ antidiagonal (2 • κ + Finsupp.single l 1), ‖coeff (jk p) (ζ' l - ζ l)‖ * W ρ (2 • κ + Finsupp.single l 1) + ∑ p ∈ antidiagonal (2 • κ), ‖coeff (jk p) (e' - e)‖ * W ρ (2 • κ)
  have wj : ∀ N : ι →₀ ℕ, ∀ p ∈ antidiagonal N, Wb ρ (jk p) = ENNReal.ofReal (W ρ N) := fun N p hp => by
    rw [← HasAntidiagonal.mem_antidiagonal.mp hp, Wb]; simp [jk]
  have W0 := fun N : ι →₀ ℕ => W_nonneg hρ.le N
  have qA : q κ = ENNReal.ofReal A' := by
    have t : ∀ (F : Ser (ι ⊕ ι)) N, ∑ p ∈ antidiagonal N, ‖coeff (jk p) F‖ₑ * Wb ρ (jk p) = ENNReal.ofReal (∑ p ∈ antidiagonal N, ‖coeff (jk p) F‖ * W ρ N) := fun F N => by
      rw [ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (norm_nonneg _) (W0 N)]
      exact sum_congr rfl fun p hp => by rw [wj N p hp, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    simp only [q, t, A']
    rw [ENNReal.ofReal_add (sum_nonneg fun l _ => sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (W0 _)) (sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (W0 _)),
      ENNReal.ofReal_sum_of_nonneg fun l _ => sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (W0 _)]
  rw [qA, ← ENNReal.ofReal_mul (by unfold sl; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set E := √(Real.exp 1 * (2 * deg κ + 1))
  have E1 : 1 ≤ E := Real.one_le_sqrt.mpr (by nlinarith [Real.add_one_le_exp 1, (Nat.cast_nonneg (deg κ) : (0 : ℝ) ≤ deg κ)])
  have wA : ρ ^ (2 * deg κ) * w κ * A ≤ E * ρ⁻¹ * A' := by
    have r0 : 0 ≤ ρ ^ (2 * deg κ) := by positivity
    have ri : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).mpr ρ1
    have x1 : ∀ l, ρ ^ (2 * deg κ) * w κ ≤ E * ρ⁻¹ * W ρ (2 • κ + Finsupp.single l 1) := fun l => by
      have d : deg (2 • κ + Finsupp.single l 1) = 2 * deg κ + 1 := by
        rw [deg_add, dbl, deg_add]; congr 1
        · ring
        · simp [deg, Finsupp.single_apply]
      calc _ ≤ ρ ^ (2 * deg κ) * (E * √(w (2 • κ + Finsupp.single l 1))) := by gcongr; exact w_add_single κ l
        _ = _ := by rw [W, d, pow_succ]; field_simp
    have x2 : ρ ^ (2 * deg κ) * w κ ≤ E * ρ⁻¹ * W ρ (2 • κ) := by
      have : W ρ (2 • κ) = ρ ^ (2 * deg κ) * w κ := by rw [W, w_dbl, dbl, deg_add, two_mul]
      rw [this]; exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le E1 ri)
    simp only [A, A', mul_add, mul_sum]
    refine add_le_add (sum_le_sum fun l _ => sum_le_sum fun p _ => ?_) (sum_le_sum fun p _ => ?_)
    · have := mul_le_mul_of_nonneg_right (x1 l) (norm_nonneg (coeff (jk p) (ζ' l - ζ l))); linarith
    · have := mul_le_mul_of_nonneg_right x2 (norm_nonneg (coeff (jk p) (e' - e))); linarith
  have A'0 : 0 ≤ A' := add_nonneg (sum_nonneg fun l _ => sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (W0 _)) (sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (W0 _))
  have pl := poly_loss t0 t1 κ
  have Pr0 : 0 ≤ ∏ i, √(1 + 4 * (κ i : ℝ)) := prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have ri0 : 0 ≤ ρ⁻¹ := (inv_pos.mpr hρ).le
  calc c * ((Real.exp 1 * deg κ) ^ 2 * w κ * (2 * A)) * Wt (ρ * τ) κ
      = c * Real.exp 1 ^ 2 * 2 * ((deg κ : ℝ) ^ 2 * (∏ i, √(1 + 4 * (κ i : ℝ))) * τ ^ (2 * deg κ)) * (ρ ^ (2 * deg κ) * w κ * A) := by rw [wtθ, Wt]; ring
    _ ≤ c * Real.exp 1 ^ 2 * 2 * ((deg κ : ℝ) ^ 2 * (∏ i, √(1 + 4 * (κ i : ℝ))) * τ ^ (2 * deg κ)) * (E * ρ⁻¹ * A') := by gcongr
    _ = c * Real.exp 1 ^ 2 * 2 * ((deg κ : ℝ) ^ 2 * E * (∏ i, √(1 + 4 * (κ i : ℝ))) * τ ^ (2 * deg κ)) * (ρ⁻¹ * A') := by ring
    _ ≤ c * Real.exp 1 ^ 2 * 2 * (8 * (4 * (2 / (1 - θ))) ^ (Fintype.card ι + 3)) * (ρ⁻¹ * A') := by gcongr
    _ = _ := by unfold sl; ring
end small
end Treschev.N
#print axioms Treschev.N.small_pert
#print axioms Treschev.N.Eqn.SF
#print axioms Treschev.N.Big.real
