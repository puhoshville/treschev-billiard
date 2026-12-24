import Treschev.N.Norm
/-! # n dimensions: local linear operators on series, composition, chain rule

A linear operator is local if every coefficient of the result depends on finitely many coefficients of the
argument. Derivatives, substitutions and Taylor remainders are local. A local operator is determined by its
values on monomials, and so is a bound of its norm. -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {α σ β : Type*}

abbrev Ser (α : Type*) := MvPowerSeries α ℂ

def Loc (L : Ser σ →ₗ[ℂ] Ser α) : Prop :=
  ∀ p, ∃ S : Finset (σ →₀ ℕ), ∀ F, (∀ N ∈ S, coeff N F = 0) → coeff p (L F) = 0

theorem Loc.add {L L' : Ser σ →ₗ[ℂ] Ser α} (h : Loc L) (h' : Loc L') : Loc (L + L') := fun p => by
  classical
  obtain ⟨S, hS⟩ := h p
  obtain ⟨S', hS'⟩ := h' p
  refine ⟨S ∪ S', fun F hF => ?_⟩
  rw [LinearMap.add_apply, map_add, hS F fun N hN => hF N (mem_union_left _ hN), hS' F fun N hN => hF N (mem_union_right _ hN), add_zero]
theorem Loc.neg {L : Ser σ →ₗ[ℂ] Ser α} (h : Loc L) : Loc (-L) := fun p => by
  obtain ⟨S, hS⟩ := h p
  exact ⟨S, fun F hF => by rw [LinearMap.neg_apply, map_neg, hS F hF, neg_zero]⟩
theorem Loc.sub {L L' : Ser σ →ₗ[ℂ] Ser α} (h : Loc L) (h' : Loc L') : Loc (L - L') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem Loc.zero : Loc (0 : Ser σ →ₗ[ℂ] Ser α) := fun p => ⟨∅, fun F _ => by simp⟩
theorem Loc.sum {κ : Type*} (s : Finset κ) (L : κ → Ser σ →ₗ[ℂ] Ser α) (h : ∀ i, Loc (L i)) : Loc (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Loc.zero
  | insert a s ha ih => rw [sum_insert ha]; exact (h a).add ih
theorem Loc.comp {L : Ser σ →ₗ[ℂ] Ser α} {M : Ser α →ₗ[ℂ] Ser β} (hM : Loc M) (hL : Loc L) : Loc (M ∘ₗ L) := fun p => by
  classical
  obtain ⟨S, hS⟩ := hM p
  choose T hT using hL
  exact ⟨S.biUnion T, fun F hF => hS _ fun N hN => hT N F fun K hK => hF K (mem_biUnion.mpr ⟨N, hN, hK⟩)⟩

/-- multiplication by a fixed series -/
noncomputable def mulL (G : Ser α) : Ser α →ₗ[ℂ] Ser α := LinearMap.mulLeft ℂ G
theorem mulL_apply (G F : Ser α) : mulL G F = G * F := rfl
theorem Loc.mulL (G : Ser α) : Loc (mulL G) := fun p => by
  classical
  refine ⟨Finset.Iic p, fun F hF => ?_⟩
  rw [mulL_apply, coeff_mul]
  refine sum_eq_zero fun q hq => ?_
  rw [hF q.2 (Finset.mem_Iic.mpr (by rw [← HasAntidiagonal.mem_antidiagonal.mp hq]; exact le_add_self)), mul_zero]

/-- partial derivative -/
noncomputable def D (i : σ) : Ser σ →ₗ[ℂ] Ser σ := (pderiv (R := ℂ) i).toLinearMap
theorem D_apply (i : σ) (F : Ser σ) : D i F = pderiv i F := rfl
theorem coeff_D (i : σ) (F : Ser σ) (N) : coeff N (D i F) = coeff (N + Finsupp.single i 1) F * (N i + 1) := coeff_pderiv F N
theorem D_mul (i : σ) (F G : Ser σ) : D i (F * G) = F * D i G + G * D i F := (pderiv i).leibniz F G
theorem Loc.D (i : σ) : Loc (D i) := fun p => ⟨{p + Finsupp.single i 1}, fun F hF => by
  rw [coeff_D, hF _ (mem_singleton_self _), zero_mul]⟩
theorem D_comm (i j : σ) (F : Ser σ) : D i (D j F) = D j (D i F) := by
  classical
  ext N
  simp only [coeff_D, Finsupp.add_apply]
  rw [add_right_comm]
  by_cases h : i = j
  · subst h; rfl
  · simp [Finsupp.single_apply, h, Ne.symm h]; ring

/-- substitution F ↦ F(a) -/
noncomputable def sb {a : σ → Ser α} (ha : HasSubst a) : Ser σ →ₗ[ℂ] Ser α := (substAlgHom (R := ℂ) ha).toLinearMap
theorem sb_apply {a : σ → Ser α} (ha : HasSubst a) (F : Ser σ) : sb ha F = subst a F := substAlgHom_apply ha F
theorem Loc.sb {a : σ → Ser α} (ha : HasSubst a) : Loc (sb ha) := fun p => by
  have fin : {d : σ →₀ ℕ | coeff p (d.prod fun s e => a s ^ e) ≠ 0}.Finite := by
    refine (coeff_subst_finite (R := ℂ) ha (fun _ => 1) p).subset fun d hd => ?_
    change (1 : ℂ) • _ ≠ 0
    rwa [one_smul]
  refine ⟨fin.toFinset, fun F hF => ?_⟩
  rw [sb_apply, coeff_subst ha]
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  by_cases h : coeff p (d.prod fun s e => a s ^ e) = 0
  · rw [h, smul_zero]
  · rw [hF d, zero_smul]
    exact fin.mem_toFinset.mpr h

theorem subst_zero' {a : σ → Ser α} (ha : HasSubst a) : subst a (0 : Ser σ) = 0 := by rw [← sb_apply ha, map_zero]
theorem subst_one' {a : σ → Ser α} (ha : HasSubst a) : subst a (1 : Ser σ) = 1 := by
  rw [← substAlgHom_apply (R := ℂ) ha, map_one]

/-- the part of F supported on S -/
theorem coeff_fin_sum (S : Finset (σ →₀ ℕ)) (F : Ser σ) (N) (hN : N ∈ S) :
    coeff N (F - ∑ K ∈ S, coeff K F • monomial K (1 : ℂ)) = 0 := by
  classical
  simp only [map_sub, map_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq, ite_eq_left hN, sub_self]

theorem Loc.coeff_eq {L : Ser σ →ₗ[ℂ] Ser α} (h : Loc L) (p) :
    ∃ S : Finset (σ →₀ ℕ), ∀ F, coeff p (L F) = ∑ K ∈ S, coeff K F * coeff p (L (monomial K 1)) := by
  obtain ⟨S, hS⟩ := h p
  refine ⟨S, fun F => ?_⟩
  have := hS _ (coeff_fin_sum S F)
  rw [map_sub, map_sub, sub_eq_zero] at this
  rw [this, map_sum, map_sum]
  exact sum_congr rfl fun K _ => by rw [map_smul, coeff_smul]

theorem Loc.ext {L L' : Ser σ →ₗ[ℂ] Ser α} (h : Loc L) (h' : Loc L') (e : ∀ N, L (monomial N 1) = L' (monomial N 1)) : L = L' := by
  refine LinearMap.ext fun F => MvPowerSeries.ext fun p => ?_
  obtain ⟨S, hS⟩ := (h.sub h').coeff_eq p
  have := hS F
  rw [sum_eq_zero fun K _ => by rw [LinearMap.sub_apply, e, sub_self, map_zero, mul_zero]] at this
  rwa [LinearMap.sub_apply, map_sub, sub_eq_zero] at this

theorem Loc.ext_poly {L L' : Ser σ →ₗ[ℂ] Ser α} (h : Loc L) (h' : Loc L') (e : ∀ p : MvPolynomial σ ℂ, L p = L' p) : L = L' :=
  h.ext h' fun N => by rw [← MvPolynomial.coe_monomial]; exact e _

/-- **Norm of a local operator from its values on monomials.** -/
theorem Loc.norm {L : Ser σ →ₗ[ℂ] Ser α} (h : Loc L) {P : (α →₀ ℕ) → ℝ≥0∞} {Q : (σ →₀ ℕ) → ℝ≥0∞} {B : ℝ≥0∞}
    (b : ∀ N, nc P (L (monomial N 1)) ≤ B * Q N) (F : Ser σ) : nc P (L F) ≤ B * nc Q F := by
  calc nc P (L F) ≤ ∑' p, ∑' K, ‖coeff K F‖ₑ * (‖coeff p (L (monomial K 1))‖ₑ * P p) := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        obtain ⟨S, hS⟩ := h.coeff_eq p
        rw [hS F]
        refine le_trans ?_ (ENNReal.sum_le_tsum S)
        refine (mul_le_mul' (enorm_sum_le _ _) le_rfl).trans (le_of_eq ?_)
        rw [sum_mul]; exact sum_congr rfl fun K _ => by rw [enorm_mul, mul_assoc]
    _ = ∑' K, ‖coeff K F‖ₑ * nc P (L (monomial K 1)) := by
        rw [ENNReal.tsum_comm]; exact tsum_congr fun K => ENNReal.tsum_mul_left
    _ ≤ ∑' K, B * (‖coeff K F‖ₑ * Q K) := ENNReal.tsum_le_tsum fun K => by
        refine (mul_le_mul' le_rfl (b K)).trans (le_of_eq (by ring))
    _ = _ := ENNReal.tsum_mul_left

/-- **Chain rule.** -/
theorem chain [Fintype σ] {a : σ → Ser α} (ha : HasSubst a) (i : α) (F : Ser σ) :
    D i (subst a F) = ∑ s, D i (a s) * subst a (D s F) := by
  classical
  have e : D i ∘ₗ sb ha = ∑ s, mulL (D i (a s)) ∘ₗ sb ha ∘ₗ D s := by
    refine ((Loc.D i).comp (Loc.sb ha)).ext_poly (Loc.sum _ _ fun s => (Loc.mulL _).comp ((Loc.sb ha).comp (Loc.D s))) fun p => ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, mulL_apply, sb_apply]
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.coe_C, subst_C]
      simp only [D_apply, pderiv_C, subst_zero' ha, mul_zero, sum_const_zero]
    | add p q hp hq =>
      rw [MvPolynomial.coe_add]
      simp only [subst_add ha, map_add, hp, hq, mul_add, sum_add_distrib]
    | mul_X p j hp =>
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, subst_mul ha, subst_X ha, D_mul, hp]
      have : ∀ s, subst a (D s ((p : Ser σ) * X j)) = (if s = j then subst a (p : Ser σ) else 0) + a j * subst a (D s (p : Ser σ)) := fun s => by
        rw [D_mul, subst_add ha, subst_mul ha, subst_mul ha, subst_X ha]
        congr 1
        by_cases h : s = j
        · subst h; rw [D_apply, pderiv_X_self, subst_one' ha, mul_one, ite_eq_left rfl]
        · rw [D_apply, pderiv_X_of_ne (Ne.symm h), subst_zero' ha, mul_zero, ite_eq_right h]
      simp only [this, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
      rw [mul_sum, mul_comm (subst a (p : Ser σ))]
      exact congrArg _ (sum_congr rfl fun s _ => mul_left_comm _ _ _)
  have := LinearMap.congr_fun e F
  simpa only [LinearMap.sum_apply, LinearMap.comp_apply, mulL_apply, sb_apply] using this

/-- the ball weight is attained at a point of the ball -/
theorem W_attained {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ι →₀ ℕ) :
    ∃ r : ι → ℝ, (∀ i, 0 ≤ r i) ∧ ∑ i, r i ^ 2 ≤ ρ ^ 2 ∧ ∏ i, r i ^ K i = W ρ K := by
  refine ⟨fun i => ρ * √(dir K i), fun i => mul_nonneg hρ (Real.sqrt_nonneg _), ?_, ?_⟩
  · simp only [mul_pow, Real.sq_sqrt (dir_nonneg K _)]
    rw [← mul_sum]; exact mul_le_of_le_one_right (sq_nonneg _) (dir_sum K)
  · have e : √(w K) = ∏ i, √(dir K i) ^ K i := by
      rw [Real.sqrt_eq_iff_mul_self_eq (w_pos K).le (prod_nonneg fun i _ => by positivity), ← prod_mul_distrib, w, qp]
      exact prod_congr rfl fun i _ => by rw [← mul_pow, Real.mul_self_sqrt (dir_nonneg K i)]
    simp only [mul_pow, prod_mul_distrib]
    rw [W, e, prod_pow_eq_pow_sum, deg]

/-- the ball weight for series of x ∈ ℂⁿ -/
noncomputable def Wn {ι : Type*} [Fintype ι] (ρ : ℝ) (N : ι →₀ ℕ) : ℝ≥0∞ := ENNReal.ofReal (W ρ N)

theorem nc_prod {P : (α →₀ ℕ) → ℝ≥0∞} (h : IsW P) {κ : Type*} (s : Finset κ) (F : κ → Ser α) :
    nc P (∏ i ∈ s, F i) ≤ ∏ i ∈ s, nc P (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nc_one h]
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha]; exact (nc_mul h _ _).trans (mul_le_mul' le_rfl ih)
theorem nc_monomial {P : (α →₀ ℕ) → ℝ≥0∞} (N : α →₀ ℕ) (c : ℂ) : nc P (monomial N c) = ‖c‖ₑ * P N := by
  classical
  rw [nc, tsum_eq_single N fun p hp => by rw [coeff_monomial, ite_eq_right hp]; simp]
  rw [coeff_monomial, ite_eq_left rfl]
end Treschev.N
#print axioms Treschev.N.chain
#print axioms Treschev.N.W_attained
