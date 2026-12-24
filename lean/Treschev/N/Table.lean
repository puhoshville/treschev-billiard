import Treschev.N.Sym
import Treschev.N.Compose
import Treschev.N.Step
/-! # n dimensions: the correction of the table with bounds (step (a)) -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- coefficients of a local operator, over any finite set of monomials that matters -/
theorem Loc.coeff_sum {σ α : Type*} {L : Ser σ →ₗ[ℂ] Ser α} (h : Loc L) (p : α →₀ ℕ) (F : Ser σ) (B : Finset (σ →₀ ℕ))
    (hB : ∀ N ∉ B, coeff N F * coeff p (L (monomial N 1)) = 0) : coeff p (L F) = ∑ N ∈ B, coeff N F * coeff p (L (monomial N 1)) := by
  classical
  obtain ⟨A, hA⟩ := h p
  obtain ⟨A', hA'⟩ := h.coeff_eq p
  have out : ∀ N ∉ A', coeff p (L (monomial N (1 : ℂ))) = 0 := fun N hN => by
    rw [hA']; refine sum_eq_zero fun K hK => ?_
    rw [coeff_monomial, ite_eq_right (by rintro rfl; exact hN hK), zero_mul]
  rw [hA', sum_subset (subset_union_left (s₂ := B)) fun N _ hN => by rw [out N hN, mul_zero]]
  exact (sum_subset (subset_union_right (s₁ := A')) fun N _ hN => hB N hN).symm

theorem jk_diag (t : ι →₀ ℕ) (a : ι ⊕ ι) : jk (t, t) a = t (a.elim id id) := by rcases a with a | a <;> simp [jk]
omit [DecidableEq ι] in
theorem Wb_diag (ρ : ℝ) (t : ι →₀ ℕ) : Wb ρ (jk (t, t)) = ENNReal.ofReal (ball ρ t) := by
  unfold Wb ball; rw [← ball_eq]; simp [jk]
omit [DecidableEq ι] in
theorem jk_deg (t : ι →₀ ℕ) : (jk (t, t)).degree = 2 * t.degree := by
  classical
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sum_type]; simp [jk_diag, two_mul]

omit [DecidableEq ι] in
/-- θ^{2|t|}/p_t is bounded by a power of 1/(1-θ) -/
theorem pp_loss {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ < 1) (t : ι →₀ ℕ) : θ ^ (2 * deg t) / pp t ≤ (8 / (1 - θ)) ^ Fintype.card ι := by
  have d : 0 < 1 - θ := by linarith
  have e : θ ^ (2 * deg t) / pp t = ∏ i, (θ ^ (2 * t i) / Treschev.p (t i)) := by
    rw [prod_div_distrib, pp, prod_pow_eq_pow_sum, ← mul_sum]; rfl
  rw [e, ← card_univ, ← prod_const]
  refine Finset.prod_le_prod₀ (fun i _ => div_nonneg (by positivity) (p_pos _).le) fun i _ => ?_
  have p0 := p_pos (t i)
  have s1 : √(1 + 4 * (t i : ℝ)) ≤ 1 + 4 * (t i : ℝ) := by
    have n0 : (0 : ℝ) ≤ t i := Nat.cast_nonneg _
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have q : 1 / Treschev.p (t i) ≤ 1 + 4 * (t i : ℝ) := by
    rw [div_le_iff₀ p0]; exact (p_lower _).trans (by gcongr)
  have g := lin_geo t0 t1 (t i)
  have a0 : 0 ≤ θ ^ t i := pow_nonneg t0 _
  have a1 : θ ^ t i ≤ 1 := pow_le_one₀ t0 t1.le
  calc _ = θ ^ (2 * t i) * (1 / Treschev.p (t i)) := by ring
    _ ≤ θ ^ (2 * t i) * (1 + 4 * (t i : ℝ)) := by gcongr
    _ = θ ^ t i * (θ ^ t i * (1 + 4 * (t i : ℝ))) := by rw [two_mul, pow_add]; ring
    _ ≤ 1 * (θ ^ t i * (1 + 4 * (t i : ℝ))) := by gcongr
    _ ≤ 4 * (((t i : ℝ) + 2) * θ ^ t i) := by nlinarith
    _ ≤ 4 * (2 / (1 - θ)) := by gcongr
    _ = _ := by ring

theorem small_mono {ζ : ι → Ser (ι ⊕ ι)} {e : Ser (ι ⊕ ι)} {ρ ρ' : ℝ} (h0 : 0 ≤ ρ') (h : ρ' ≤ ρ) : small ζ e ρ' ≤ small ζ e ρ := by
  refine ENNReal.tsum_le_tsum fun K => mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
  unfold Wt; gcongr

/-- a series in the squares of the variables -/
def Sqr (F : Ser ι) : Prop := ∀ N, (∀ s : ι →₀ ℕ, N ≠ s + s) → coeff N F = 0

/-- the average ⟨f(ζ) e⟩ through the matrix P -/
theorem avg_series {ζ : ι → Ser (ι ⊕ ι)} {e : Ser (ι ⊕ ι)} (h : Adapted ζ e) {F : Ser ι} (hF : Sqr F) (t : ι →₀ ℕ) :
    coeff (jk (t, t)) (e * subst ζ F) = ∑ s ∈ Finset.Iic t, P ζ e t s * coeff (s + s) F := by
  have hz := h.hasSubst
  have L := (Loc.mulL e).comp (Loc.sb hz)
  have m : ∀ s : ι →₀ ℕ, coeff (jk (t, t)) ((mulL e ∘ₗ sb hz) (monomial (s + s) 1)) = P ζ e t s := fun s => by
    rw [LinearMap.comp_apply, mulL_apply, sb_mono, P, zpow, mul_comm]
    congr 2; exact prod_congr rfl fun i _ => by rw [Finsupp.add_apply, two_mul]
  have inj : Function.Injective fun s : ι →₀ ℕ => s + s := fun a b hab => by
    ext i; have := DFunLike.congr_fun hab i; simp only [Finsupp.add_apply] at this; omega
  have := L.coeff_sum (jk (t, t)) F ((Finset.Iic t).map ⟨_, inj⟩) fun N hN => by
    by_cases hs : ∃ s : ι →₀ ℕ, N = s + s
    · obtain ⟨s, rfl⟩ := hs
      rw [m, P_lower h, mul_zero]
      intro hst; exact hN (mem_map.mpr ⟨s, Finset.mem_Iic.mpr hst, rfl⟩)
    · rw [hF N fun s hs' => hs ⟨s, hs'⟩, zero_mul]
  rw [LinearMap.comp_apply, mulL_apply, sb_apply, sum_map] at this
  rw [this]; exact sum_congr rfl fun s _ => by rw [Function.Embedding.coeFn_mk, m, mul_comm]

/-- the series ∑ f_s x^{2s} -/
noncomputable def sqs (f : (ι →₀ ℕ) → ℂ) : Ser ι := fun N => if N = Finsupp.mapRange (fun k => k / 2) rfl N + Finsupp.mapRange (fun k => k / 2) rfl N then f (Finsupp.mapRange (fun k => k / 2) rfl N) else 0
omit [Fintype ι] [DecidableEq ι] in
theorem half_dbl (s : ι →₀ ℕ) : Finsupp.mapRange (fun k => k / 2) rfl (s + s) = s := by ext i; simp; omega
theorem coeff_sqs (f : (ι →₀ ℕ) → ℂ) (s : ι →₀ ℕ) : coeff (s + s) (sqs f) = f s := by
  classical
  change (if _ then _ else _) = _; rw [half_dbl, ite_eq_left rfl]
theorem sqs_sqr (f : (ι →₀ ℕ) → ℂ) : Sqr (sqs f) := fun N h => by
  classical
  exact ite_eq_right (h _)
omit [DecidableEq ι] in
theorem nc_sqr {F : Ser ι} (hF : Sqr F) (ρ : ℝ) : nc (Wn ρ) F = ∑' s, ‖coeff (s + s) F‖ₑ * ENNReal.ofReal (ball ρ s) := by
  have inj : Function.Injective fun s : ι →₀ ℕ => s + s := fun a b hab => by
    ext i; have := DFunLike.congr_fun hab i; simp only [Finsupp.add_apply] at this; omega
  rw [nc, ← inj.tsum_eq (f := fun p => ‖coeff p F‖ₑ * Wn ρ p)]
  · exact tsum_congr fun s => by rw [Wn, ball_eq]; rfl
  · intro N hN
    by_contra hc
    exact hN (by simp only; rw [hF N fun s hs => hc ⟨s, hs.symm⟩]; simp)

section
variable {lam : ι → ℂ} (hl : ∀ i, lam i ≠ 0) (S : Ser (ι ⊕ ι)) {φ : ι → Ser (ι ⊕ ι)} (h0 : ∀ i, constantCoeff (φ i) = 0)
include h0

/-- **The average of S is controlled by the error** (Noether). -/
theorem noether_bound {ρ : ℝ} (hρ : 0 ≤ ρ) (ρ1 : ρ ≤ 1) {ϵ z : ℝ≥0∞} (hE : ∀ i, nc (Wb ρ) (Err hl S φ i) ≤ ϵ) (hZ : ∀ i a, nc (Wb ρ) (D a (φ i)) ≤ z) :
    ∑' t : ι →₀ ℕ, ‖(if t = 0 then 0 else -coeff (jk (t, t)) (subst (el φ (pl hl φ)) S))‖ₑ * ENNReal.ofReal (ball ρ t) ≤
      Fintype.card ι * (Fintype.card ι * (ϵ * z)) := by
  classical
  have hP := isW_ball (ι := ι) hρ
  set N : ι → Ser (ι ⊕ ι) := fun a => ∑ i, Err hl S φ i * EF (Sum.inl a) (φ i)
  have nX : ∀ a : ι ⊕ ι, nc (Wb ρ) (X a : Ser (ι ⊕ ι)) ≤ 1 := fun a => by
    rw [X, nc_monomial, enorm_one, one_mul, Wb, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have w1 : ∀ l : ι, W ρ (Finsupp.single l 1) ≤ 1 := fun l => by
      have a : w (Finsupp.single l 1 : ι →₀ ℕ) ≤ 1 := Finset.prod_le_one₀ (fun i _ => pow_nonneg (dir_nonneg _ i) _) fun i _ =>
        pow_le_one₀ (dir_nonneg _ i) (div_le_one_of_le₀ (by exact_mod_cast le_deg _ i) (Nat.cast_nonneg _))
      have b : √(w (Finsupp.single l 1 : ι →₀ ℕ)) ≤ 1 := Real.sqrt_le_one.mpr a
      unfold W
      exact mul_le_one₀ (pow_le_one₀ hρ ρ1) (Real.sqrt_nonneg _) b
    rcases a with a | a
    · have : (Finsupp.sumFinsuppAddEquivProdFinsupp (Finsupp.single (Sum.inl a) 1 : ι ⊕ ι →₀ ℕ)) = (Finsupp.single a 1, 0) := by
        rw [← jk_inl]; exact AddEquiv.apply_symm_apply _ _
      rw [this, add_zero]; exact w1 a
    · have : (Finsupp.sumFinsuppAddEquivProdFinsupp (Finsupp.single (Sum.inr a) 1 : ι ⊕ ι →₀ ℕ)) = (0, Finsupp.single a 1) := by
        rw [← jk_inr]; exact AddEquiv.apply_symm_apply _ _
      rw [this, zero_add]; exact w1 a
  have nN : ∀ a, nc (Wb ρ) (N a) ≤ Fintype.card ι * (ϵ * z) := fun a => by
    refine (nc_sum _ _).trans ((sum_le_sum fun i _ => (nc_mul hP _ _).trans (mul_le_mul' (hE i) ((nc_mul hP _ _).trans (mul_le_mul' (nX _) (hZ i _))))).trans_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, one_mul]
  have inj : Function.Injective fun t : ι →₀ ℕ => jk (t, t) := fun a b hab => by
    have := jk_inj.mp hab; exact (Prod.mk.inj this).1
  calc _ ≤ ∑' t : ι →₀ ℕ, ∑ a, ‖coeff (jk (t, t)) (N a)‖ₑ * Wb ρ (jk (t, t)) := by
        refine ENNReal.tsum_le_tsum fun t => ?_
        split_ifs with ht
        · simp
        obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp ht
        have ha : t a ≠ 0 := by simpa using ha
        rw [Wb_diag, enorm_neg]
        refine le_trans (mul_le_mul' ?_ le_rfl) (single_le_sum (f := fun a => ‖coeff (jk (t, t)) (N a)‖ₑ * ENNReal.ofReal (ball ρ t)) (fun _ _ => zero_le) (mem_univ a))
        rw [noether hl S φ h0, enorm_mul, jk_diag]
        refine le_mul_of_one_le_left' ?_
        rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
    _ = ∑ a, ∑' t : ι →₀ ℕ, ‖coeff (jk (t, t)) (N a)‖ₑ * Wb ρ (jk (t, t)) := Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ ∑ a : ι, (Fintype.card ι * (ϵ * z) : ℝ≥0∞) := sum_le_sum fun a _ => (ENNReal.tsum_comp_le_tsum_of_injective inj fun p => ‖coeff p (N a)‖ₑ * Wb ρ p).trans (nN a)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- the loss of the table step -/
noncomputable def tl (ι : Type*) [Fintype ι] (θ : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((8 / (1 - θ)) ^ Fintype.card ι)

/-- **The table step**: the averaged equation has a solution f controlled by the error. -/
theorem table_step [Nonempty ι] {ζ : ι → Ser (ι ⊕ ι)} {e : Ser (ι ⊕ ι)} (h : Adapted ζ e) {ρ θ : ℝ} (hρ : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (t0 : 0 ≤ θ) (t1 : θ < 1)
    (hs : ENNReal.ofReal (2 * 9 ^ Fintype.card ι) * (small ζ e (ρ * θ) * (1 - small ζ e (ρ * θ))⁻¹) ≤ 1 / 2)
    {ϵ z : ℝ≥0∞} (hE : ∀ i, nc (Wb ρ) (Err hl S φ i) ≤ ϵ) (hZ : ∀ i a, nc (Wb ρ) (D a (φ i)) ≤ z) :
    ∃ f : Ser ι, Sqr f ∧ nc (Wn (ρ * θ)) f ≤ 2 * (tl ι θ * (Fintype.card ι * (Fintype.card ι * (ϵ * z)))) ∧
      (∀ t : ι →₀ ℕ, t ≠ 0 → coeff (jk (t, t)) (e * subst ζ f) = -coeff (jk (t, t)) (subst (el φ (pl hl φ)) S)) ∧
      ∀ n, (∀ i, Eqn n (Err hl S φ i) 0) → Eqn (n + 1) f 0 := by
  set g : (ι →₀ ℕ) → ℂ := fun t => if t = 0 then 0 else -coeff (jk (t, t)) (subst (el φ (pl hl φ)) S)
  obtain ⟨⟨f, hf, _⟩, hb⟩ := lemma_one h (mul_nonneg hρ t0) hs g
  refine ⟨sqs f, sqs_sqr f, ?_, fun t ht => ?_, fun n hn p hp => ?_⟩
  · rw [nc_sqr (sqs_sqr f)]; simp only [coeff_sqs]
    refine (hb f hf).trans (mul_le_mul' le_rfl ?_)
    refine le_trans ?_ (mul_le_mul' le_rfl (noether_bound hl S h0 hρ ρ1 hE hZ))
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun t => ?_
    rw [mul_left_comm]
    refine mul_le_mul' le_rfl ?_
    have d1 : 0 < 1 - θ := by linarith
    rw [← ENNReal.ofReal_div_of_pos (pp_pos _), tl, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have w0 := (w_pos t).le
    calc _ = (θ ^ (2 * deg t) / pp t) * ball ρ t := by unfold ball; rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pp_loss t0 t1 t) (by unfold ball; positivity)
  · rw [avg_series h (sqs_sqr f)]; simp only [coeff_sqs]; rw [hf]; exact ite_eq_right ht
  · rw [map_zero]
    by_cases hN : ∃ s : ι →₀ ℕ, p = s + s
    swap
    · exact sqs_sqr f p fun s hs => hN ⟨s, hs⟩
    obtain ⟨s, rfl⟩ := hN
    rw [coeff_sqs]
    have g0 : ∀ t : ι →₀ ℕ, 2 * t.degree < n + 1 → g t = 0 := fun t ht => by
      by_cases h0' : t = 0
      · exact ite_eq_left h0'
      obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp h0'
      have ha : t a ≠ 0 := by simpa using ha
      have nn := noether hl S φ h0 (Sum.inl a) t
      have z : coeff (jk (t, t)) (∑ i, Err hl S φ i * EF (Sum.inl a) (φ i)) = 0 := by
        have := Eqn.sum (n := n + 1) (s := univ) (f := fun i => EF (Sum.inl a) (φ i) * Err hl S φ i) (g := fun i => EF (Sum.inl a) (φ i) * 0) fun i _ =>
          Eqn.gain (by rw [EF, map_mul, constantCoeff_X, zero_mul]) (hn i)
        have := this (jk (t, t)) (by rw [jk_deg]; exact ht)
        simpa [mul_comm] using this
      rw [z, jk_diag] at nn
      have := (mul_eq_zero.mp nn.symm).resolve_left (by exact_mod_cast ha)
      simp only [g]; rw [this]; simp
    have key : ∀ t : ι →₀ ℕ, 2 * t.degree < n + 1 → f t = 0 := fun t => by
      induction t using WellFoundedLT.induction with
      | ind t ih =>
        intro ht
        have := hf t
        rw [g0 t ht, sum_Iic, sum_eq_zero fun s hs => ?_, add_zero, P_diag h] at this
        · exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast (pp_pos t).ne')
        · have lt := Finset.mem_Iio.mp hs
          rw [ih s lt ((Nat.mul_le_mul_left 2 (Finsupp.degree_mono lt.le)).trans_lt ht), mul_zero]
    exact key s (by rw [map_add] at hp; omega)
end
end Treschev.N
#print axioms Treschev.N.table_step
