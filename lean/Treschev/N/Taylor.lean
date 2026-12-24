import Treschev.N.Local
/-! # n dimensions: Cauchy estimates and the Taylor formula on the ball -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {α ι : Type*} [Fintype ι]

/-- one term of (r+y)^N is at most the ball weight of the larger radius -/
theorem shift {ρ ρ' y : ℝ} (h0 : 0 ≤ ρ') (hρ : 0 < ρ) (hy : 0 ≤ y) (h : ρ' + Fintype.card ι * y ≤ ρ) (N K : ι →₀ ℕ)
    (M : ι → ℕ) (hK : ∀ i, K i + M i = N i) :
    (∏ i, ((N i).choose (M i) : ℝ)) * W ρ' K * y ^ (∑ i, M i) ≤ W ρ N := by
  obtain ⟨r, r0, rs, rK⟩ := W_attained h0 K
  have rb : ∀ i, r i ≤ ρ' := fun i => by
    refine le_of_sq_le_sq ?_ h0 |> fun h => h
    exact (single_le_sum (f := fun i => r i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans rs
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have nn : n ≤ n ^ 2 := by rw [hn]; exact_mod_cast Nat.le_self_pow two_ne_zero _
  have s1 : ∑ i, r i ≤ n * ρ' := by
    refine (sum_le_sum fun i _ => rb i).trans (le_of_eq ?_); simp [n]
  have s2 : ∑ i, (r i + y) ^ 2 ≤ ρ ^ 2 := by
    have e : ∑ i, (r i + y) ^ 2 = ∑ i, r i ^ 2 + 2 * y * ∑ i, r i + n * y ^ 2 := by
      simp only [add_sq, sum_add_distrib, mul_sum]; simp [n]; exact sum_congr rfl fun i _ => by ring
    calc _ ≤ (ρ' + n * y) ^ 2 := by
          rw [e]; nlinarith [mul_le_mul_of_nonneg_left s1 hy, mul_le_mul_of_nonneg_right nn (sq_nonneg y)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h 2
  refine le_trans ?_ (prod_le_W hρ (fun i => r i + y) (fun i => add_nonneg (r0 i) hy) s2 N)
  rw [← rK, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => by have := r0 i; positivity) fun i _ => ?_
  rw [add_pow]
  have m : K i ∈ range (N i + 1) := mem_range.mpr (by have := hK i; omega)
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun m => r i ^ m * y ^ (N i - m) * ((N i).choose m : ℝ)) (fun m _ => by have := r0 i; positivity) m)
  have e1 : N i - K i = M i := by have := hK i; omega
  have e2 : (N i).choose (K i) = (N i).choose (M i) := Nat.choose_symm_of_eq_add (hK i).symm
  simp only [e1, e2]; ring

/-- **Cauchy estimate**, for any weight that is the ball weight of an additive function of the exponent. -/
theorem D_norm {ρ ρ' y : ℝ} (h0 : 0 ≤ ρ') (hρ : 0 < ρ) (hy : 0 < y) (h : ρ' + Fintype.card ι * y ≤ ρ)
    (φ : (α →₀ ℕ) →+ (ι →₀ ℕ)) (s : α) (l : ι) (hs : φ (Finsupp.single s 1) = Finsupp.single l 1) (F : Ser α) :
    nc (fun N => Wn ρ' (φ N)) (D s F) ≤ ENNReal.ofReal y⁻¹ * nc (fun N => Wn ρ (φ N)) F := by
  classical
  refine (Loc.D s).norm (fun N => ?_) F
  have e : D s (monomial N (1 : ℂ)) = monomial (N - Finsupp.single s 1) (N s : ℂ) := by
    rw [D_apply, ← MvPolynomial.coe_monomial, pderiv_coe, MvPolynomial.pderiv_monomial, MvPolynomial.coe_monomial, one_mul]
  rw [e, nc_monomial]
  rcases Nat.eq_zero_or_pos (N s) with hN | hN
  · simp [hN]
  obtain ⟨N', rfl⟩ : ∃ N' : α →₀ ℕ, N = N' + Finsupp.single s 1 :=
    ⟨N - Finsupp.single s 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hN)).symm⟩
  rw [add_tsub_cancel_right]
  have ge : (N' + Finsupp.single s 1 : α →₀ ℕ) s ≤ (φ (N' + Finsupp.single s 1)) l := by
    set k := (N' + Finsupp.single s 1 : α →₀ ℕ) s
    have a : N' + Finsupp.single s 1 = (N' + Finsupp.single s 1 - Finsupp.single s k) + k • Finsupp.single s 1 := by
      rw [show k • Finsupp.single s 1 = Finsupp.single s k by simp]
      exact (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (le_of_eq rfl))).symm
    rw [a, map_add, map_nsmul, hs]; simp
  have S := shift h0 hρ hy.le h (φ (N' + Finsupp.single s 1)) (φ N') (Pi.single l 1) fun i => by
    rw [map_add, hs, Finsupp.add_apply]; congr 1
  have c : ∏ i, (((φ (N' + Finsupp.single s 1)) i).choose ((Pi.single l 1 : ι → ℕ) i) : ℝ) = (φ (N' + Finsupp.single s 1)) l := by
    rw [prod_eq_single l (fun i _ hi => by simp [hi]) (by simp)]; simp
  have d : ∑ i, (Pi.single l 1 : ι → ℕ) i = 1 := by simp
  rw [c, d, pow_one] at S
  rw [Wn, Wn, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Complex.norm_natCast, inv_mul_eq_div, le_div_iff₀ hy]
  refine le_trans ?_ S
  have := W_nonneg h0 (φ N')
  have ge' : (((N' + Finsupp.single s 1 : α →₀ ℕ) s : ℕ) : ℝ) ≤ ((φ (N' + Finsupp.single s 1)) l : ℕ) := by exact_mod_cast ge
  gcongr

/-- total exponents j+k of z^j w^k -/
noncomputable def tot : (ι ⊕ ι →₀ ℕ) →+ (ι →₀ ℕ) :=
  (AddMonoidHom.fst (ι →₀ ℕ) (ι →₀ ℕ) + AddMonoidHom.snd (ι →₀ ℕ) (ι →₀ ℕ)).comp (Finsupp.sumFinsuppAddEquivProdFinsupp (α := ι) (β := ι) (M := ℕ)).toAddMonoidHom
theorem Wb_eq (ρ : ℝ) : Wb (ι := ι) ρ = fun x => Wn ρ (tot x) := rfl
theorem tot_inl (l : ι) : tot (Finsupp.single (Sum.inl l) 1) = Finsupp.single l 1 := by
  classical
  ext i; simp [tot, Finsupp.single_apply]
theorem tot_inr (l : ι) : tot (Finsupp.single (Sum.inr l) 1) = Finsupp.single l 1 := by
  classical
  ext i; simp [tot, Finsupp.single_apply]

theorem D_ball {ρ ρ' y : ℝ} (h0 : 0 ≤ ρ') (hρ : 0 < ρ) (hy : 0 < y) (h : ρ' + Fintype.card ι * y ≤ ρ) (s : ι ⊕ ι) (F : Ser (ι ⊕ ι)) :
    nc (Wb ρ') (D s F) ≤ ENNReal.ofReal y⁻¹ * nc (Wb ρ) F := by
  rw [Wb_eq, Wb_eq]
  rcases s with l | l
  · exact D_norm h0 hρ hy h tot _ l (tot_inl l) F
  · exact D_norm h0 hρ hy h tot _ l (tot_inr l) F
theorem D_one {ρ ρ' y : ℝ} (h0 : 0 ≤ ρ') (hρ : 0 < ρ) (hy : 0 < y) (h : ρ' + Fintype.card ι * y ≤ ρ) (l : ι) (F : Ser ι) :
    nc (Wn ρ') (D l F) ≤ ENNReal.ofReal y⁻¹ * nc (Wn ρ) F :=
  D_norm h0 hρ hy h (AddMonoidHom.id _) l l rfl F

theorem W_mono {ρ ρ' : ℝ} (h0 : 0 ≤ ρ') (h : ρ' ≤ ρ) (N : ι →₀ ℕ) : W ρ' N ≤ W ρ N := by
  unfold W; gcongr
theorem nc_mono {P Q : (α →₀ ℕ) → ℝ≥0∞} (h : ∀ N, P N ≤ Q N) (F : Ser α) : nc P F ≤ nc Q F :=
  ENNReal.tsum_le_tsum fun N => mul_le_mul' le_rfl (h N)

/-! ### Taylor formula -/
/-- the term of (Z+η)^N of degree M in η -/
noncomputable def TM (Z η : ι → Ser α) (N : ι →₀ ℕ) (M : ι → ℕ) : Ser α :=
  ∏ i, η i ^ M i * Z i ^ (N i - M i) * ((N i).choose (M i) : Ser α)
def box (N : ι →₀ ℕ) [DecidableEq ι] : Finset (ι → ℕ) := Fintype.piFinset fun i => range (N i + 2)

theorem expand_pow [DecidableEq ι] (Z η : ι → Ser α) (N : ι →₀ ℕ) : ∏ i, (Z i + η i) ^ N i = ∑ M ∈ box N, TM Z η N M := by
  unfold TM box
  rw [← Finset.prod_univ_sum (fun i => range (N i + 2)) fun i m => η i ^ m * Z i ^ (N i - m) * ((N i).choose m : Ser α)]
  refine prod_congr rfl fun i _ => ?_
  rw [sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, mul_zero, add_zero, add_comm (Z i), add_pow]

section
variable {P : (α →₀ ℕ) → ℝ≥0∞} (hP : IsW P) {Z η : ι → Ser α} {ρ ρ' y x : ℝ} {B : ℝ≥0∞}
  (h0 : 0 ≤ ρ') (hρ : 0 < ρ) (hy : 0 ≤ y) (h : ρ' + Fintype.card ι * y ≤ ρ) (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2)
  (hZ : ∀ K : ι →₀ ℕ, nc P (∏ i, Z i ^ K i) ≤ B * Wn ρ' K) (hη : ∀ i, nc P (η i) ≤ ENNReal.ofReal (x * y))
include hP h0 hρ hy h x0 hZ hη

theorem TM_norm (N : ι →₀ ℕ) (M : ι → ℕ) : nc P (TM Z η N M) ≤ B * Wn ρ N * ENNReal.ofReal (x ^ ∑ i, M i) := by
  by_cases hM : ∃ i, N i < M i
  · obtain ⟨i, hi⟩ := hM
    have : TM Z η N M = 0 := prod_eq_zero (mem_univ i) (by rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, mul_zero])
    rw [this, nc_zero]; exact zero_le
  push Not at hM
  set K : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => N i - M i
  have hK : ∀ i, K i + M i = N i := fun i => by have := hM i; simp [K]; omega
  have e : TM Z η N M = C (∏ i, ((N i).choose (M i) : ℂ)) * (∏ i, Z i ^ K i) * ∏ i, η i ^ M i := by
    rw [map_prod, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [map_natCast]; simp only [K, Finsupp.equivFunOnFinite_symm_apply_apply]; ring
  have c0 : (0 : ℝ) ≤ ∏ i, ((N i).choose (M i) : ℝ) := by positivity
  have ne : nc P (∏ i, η i ^ M i) ≤ ENNReal.ofReal ((x * y) ^ ∑ i, M i) := by
    refine (nc_prod hP _ _).trans ?_
    rw [← prod_pow_eq_pow_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity]
    refine Finset.prod_le_prod fun i _ => (nc_pow hP _ _).trans ?_
    rw [ENNReal.ofReal_pow (by positivity)]; gcongr; exact hη i
  have S := shift h0 hρ hy h N K M hK
  rw [e]
  calc _ ≤ ENNReal.ofReal (∏ i, ((N i).choose (M i) : ℝ)) * (B * Wn ρ' K) * ENNReal.ofReal ((x * y) ^ ∑ i, M i) := by
        refine (nc_mul hP _ _).trans (mul_le_mul' ((nc_mul hP _ _).trans (mul_le_mul' (le_of_eq ?_) (hZ K))) ne)
        rw [nc_C hP, ← ofReal_norm, norm_prod]; simp only [Complex.norm_natCast]
    _ = B * ENNReal.ofReal ((∏ i, ((N i).choose (M i) : ℝ)) * W ρ' K * y ^ (∑ i, M i) * x ^ ∑ i, M i) := by
        have w0 := W_nonneg h0 K
        rw [Wn, mul_pow, mul_comm (x ^ _), ENNReal.ofReal_mul (pow_nonneg hy _), ENNReal.ofReal_mul (mul_nonneg (mul_nonneg c0 w0) (pow_nonneg hy _)),
          ENNReal.ofReal_mul (mul_nonneg c0 w0), ENNReal.ofReal_mul c0]
        ring
    _ ≤ _ := by
        rw [mul_assoc B, Wn, ← ENNReal.ofReal_mul (W_nonneg hρ.le N)]
        gcongr

include x1
theorem tail_norm [DecidableEq ι] (N : ι →₀ ℕ) (m : ℕ) :
    nc P (∑ M ∈ (box N).filter (m ≤ ∑ i, · i), TM Z η N M) ≤ B * ENNReal.ofReal (2 ^ Fintype.card ι * (2 * x) ^ m) * Wn ρ N := by
  calc _ ≤ ∑ M ∈ (box N).filter (m ≤ ∑ i, · i), B * Wn ρ N * ENNReal.ofReal (x ^ ∑ i, M i) :=
        (nc_sum _ _).trans (sum_le_sum fun M _ => TM_norm hP h0 hρ hy h x0 hZ hη N M)
    _ = B * Wn ρ N * ENNReal.ofReal (∑ M ∈ (box N).filter (m ≤ ∑ i, · i), x ^ ∑ i, M i) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, mul_sum]
    _ ≤ B * Wn ρ N * ENNReal.ofReal (2 ^ Fintype.card ι * (2 * x) ^ m) := by
        refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
        calc _ ≤ ∑ M ∈ (box N).filter (m ≤ ∑ i, · i), (2 * x) ^ m * (1 / 2) ^ ∑ i, M i := by
              refine sum_le_sum fun M hM => ?_
              obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (mem_filter.mp hM).2
              rw [hk, pow_add, pow_add]
              calc x ^ m * x ^ k ≤ x ^ m * (1 / 2) ^ k := by gcongr
                _ = _ := by rw [← mul_assoc, ← mul_pow]; congr 2; ring
          _ ≤ ∑ M ∈ box N, (2 * x) ^ m * (1 / 2) ^ ∑ i, M i :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
          _ = (2 * x) ^ m * ∏ i : ι, ∑ k ∈ range (N i + 2), (1 / 2 : ℝ) ^ k := by
              rw [← mul_sum, Finset.prod_univ_sum]; simp only [prod_pow_eq_pow_sum]; rfl
          _ ≤ (2 * x) ^ m * ∏ _i : ι, 2 := by
              gcongr; exact sum_geometric_two_le _
          _ = _ := by rw [prod_const, card_univ]; ring
    _ = _ := by ring

omit h0 hρ hy h x0 x1 hZ hη hP in
theorem sb_mono {a : ι → Ser α} (ha : HasSubst a) (N : ι →₀ ℕ) : sb ha (monomial N 1) = ∏ i, a i ^ N i := by
  rw [sb_apply, subst_monomial ha, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]

omit h0 hρ hy h x0 x1 hZ hη hP in
theorem TM_zero (Z η : ι → Ser α) (N : ι →₀ ℕ) : TM Z η N 0 = ∏ i, Z i ^ N i := by simp [TM]
omit h0 hρ hy h x0 x1 hZ hη hP in
theorem TM_one [DecidableEq ι] {a : ι → Ser α} (ha : HasSubst a) (η : ι → Ser α) (N : ι →₀ ℕ) (i : ι) :
    TM a η N (Pi.single i 1) = η i * sb ha (D i (monomial N 1)) := by
  have e : D i (monomial N (1 : ℂ)) = (N i : ℂ) • monomial (N - Finsupp.single i 1) 1 := by
    rw [D_apply, ← MvPolynomial.coe_monomial, pderiv_coe, MvPolynomial.pderiv_monomial, MvPolynomial.coe_monomial, one_mul,
      ← map_smul, smul_eq_mul, mul_one]
  rw [e, map_smul, sb_mono, TM, prod_mul_distrib, prod_mul_distrib,
    prod_eq_single i (fun j _ hj => by simp [hj]) (by simp), 
    prod_eq_single (f := fun j => (((N j).choose ((Pi.single i 1 : ι → ℕ) j) : ℕ) : Ser α)) i (fun j _ hj => by simp [hj]) (by simp)]
  have : ∏ j, a j ^ (N j - (Pi.single i 1 : ι → ℕ) j) = ∏ j, a j ^ ((N - Finsupp.single i 1 : ι →₀ ℕ) j) :=
    prod_congr rfl fun j _ => by
      congr 1; by_cases hj : j = i
      · subst hj; simp
      · simp [hj, Ne.symm hj]
  rw [this, Pi.single_eq_same, pow_one, Nat.choose_one_right, smul_eq_C_mul, map_natCast]; ring

/-- **Composition with a perturbed argument.** -/
theorem taylor_zero (hs : HasSubst (Z + η)) (F : Ser ι) :
    nc P (subst (Z + η) F) ≤ B * ENNReal.ofReal (2 ^ Fintype.card ι) * nc (Wn ρ) F := by
  classical
  rw [← sb_apply hs]
  refine (Loc.sb hs).norm (fun N => ?_) F
  have := tail_norm hP h0 hρ hy h x0 x1 hZ hη N 0
  rw [pow_zero, mul_one, filter_true_of_mem (fun _ _ => Nat.zero_le _), ← expand_pow] at this
  rw [sb_mono]; exact this

/-- **First-order remainder.** -/
theorem taylor_one (hz : HasSubst Z) (hs : HasSubst (Z + η)) (F : Ser ι) :
    nc P (subst (Z + η) F - subst Z F) ≤ B * ENNReal.ofReal (2 ^ Fintype.card ι * (2 * x)) * nc (Wn ρ) F := by
  classical
  have := ((Loc.sb hs).sub (Loc.sb hz)).norm (P := P) (Q := Wn ρ) (B := B * ENNReal.ofReal (2 ^ Fintype.card ι * (2 * x))) (fun N => ?_) F
  · simpa only [LinearMap.sub_apply, sb_apply] using this
  have t := tail_norm hP h0 hρ hy h x0 x1 hZ hη N 1
  rw [pow_one] at t
  convert t using 2
  rw [LinearMap.sub_apply, sb_mono, sb_mono]
  change ∏ i, (Z i + η i) ^ N i - _ = _
  rw [expand_pow, ← sum_filter_add_sum_filter_not (box N) (1 ≤ ∑ i, · i), ← TM_zero Z η, add_sub_assoc]
  have : (box N).filter (fun M => ¬ 1 ≤ ∑ i, M i) = {0} := by
    ext M; simp only [mem_filter, mem_singleton, box, Fintype.mem_piFinset, mem_range, not_le, Nat.lt_one_iff, sum_eq_zero_iff, mem_univ, true_imp_iff]
    exact ⟨fun h => funext h.2, by rintro rfl; simp⟩
  rw [this, sum_singleton, sub_self, add_zero]

/-- **Second-order remainder.** -/
theorem taylor_two (hz : HasSubst Z) (hs : HasSubst (Z + η)) (F : Ser ι) :
    nc P (subst (Z + η) F - subst Z F - ∑ i, η i * subst Z (D i F)) ≤
      B * ENNReal.ofReal (2 ^ Fintype.card ι * (2 * x) ^ 2) * nc (Wn ρ) F := by
  classical
  have := (((Loc.sb hs).sub (Loc.sb hz)).sub (Loc.sum univ (fun i => mulL (η i) ∘ₗ sb hz ∘ₗ D i) fun i => (Loc.mulL _).comp ((Loc.sb hz).comp (Loc.D i)))).norm
    (P := P) (Q := Wn ρ) (B := B * ENNReal.ofReal (2 ^ Fintype.card ι * (2 * x) ^ 2)) (fun N => ?_) F
  · simpa only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply, mulL_apply, sb_apply] using this
  have t := tail_norm hP h0 hρ hy h x0 x1 hZ hη N 2
  convert t using 2
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply, mulL_apply]
  rw [sb_mono, sb_mono]
  change ∏ i, (Z i + η i) ^ N i - _ - _ = _
  rw [expand_pow, ← sum_filter_add_sum_filter_not (box N) (2 ≤ ∑ i, · i), ← TM_zero Z η]
  have : (box N).filter (fun M => ¬ 2 ≤ ∑ i, M i) = insert 0 (univ.image fun i => Pi.single i 1) := by
    ext M; simp only [mem_filter, mem_insert, mem_image, mem_univ, true_and, box, Fintype.mem_piFinset, mem_range, not_le]
    constructor
    · rintro ⟨-, h2⟩
      by_cases hM : M = 0
      · exact Or.inl hM
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hM
      simp only [Pi.zero_apply] at hi
      refine Or.inr ⟨i, funext fun j => ?_⟩
      have a : ∑ j, M j = M i + ∑ j ∈ univ.erase i, M j := (add_sum_erase _ _ (mem_univ i)).symm
      by_cases hj : j = i
      · subst hj; rw [Pi.single_eq_same]; omega
      · have b := single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hj, mem_univ j⟩)
        rw [Pi.single_eq_of_ne hj]; omega
    · rintro (rfl | ⟨i, rfl⟩)
      · simp
      · refine ⟨fun j => ?_, by simp⟩
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
  have nz : (0 : ι → ℕ) ∉ univ.image fun i : ι => (Pi.single i 1 : ι → ℕ) := by
    simp only [mem_image, mem_univ, true_and, not_exists]
    intro i hi; have := congrFun hi i; simp at this
  have inj : ∀ i ∈ (univ : Finset ι), ∀ j ∈ (univ : Finset ι), (Pi.single i 1 : ι → ℕ) = Pi.single j 1 → i = j := fun i _ j _ hij => by
    by_contra hne; have := congrFun hij i; rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this; exact one_ne_zero this
  rw [this, sum_insert nz, sum_image inj]
  simp only [TM_one hz]
  abel
end
end Treschev.N
#print axioms Treschev.N.taylor_two
#print axioms Treschev.N.D_ball
