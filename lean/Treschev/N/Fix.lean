import Treschev.N.Taylor
/-! # n dimensions: fixed points of formal contractions; inverse matrices and the implicit function with bounds -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {β κ ι : Type*}

/-- a and b agree in all degrees < n -/
def Eqn (n : ℕ) (a b : Ser β) : Prop := ∀ p : β →₀ ℕ, p.degree < n → coeff p a = coeff p b
theorem Eqn.refl (n) (a : Ser β) : Eqn n a a := fun _ _ => rfl
theorem Eqn.symm {n} {a b : Ser β} (h : Eqn n a b) : Eqn n b a := fun p hp => (h p hp).symm
theorem Eqn.trans {n} {a b c : Ser β} (h : Eqn n a b) (h' : Eqn n b c) : Eqn n a c := fun p hp => (h p hp).trans (h' p hp)
theorem Eqn.mono {n m} {a b : Ser β} (h : Eqn n a b) (hm : m ≤ n) : Eqn m a b := fun p hp => h p (hp.trans_le hm)
theorem Eqn.add {n} {a b c d : Ser β} (h : Eqn n a b) (h' : Eqn n c d) : Eqn n (a + c) (b + d) := fun p hp => by rw [map_add, map_add, h p hp, h' p hp]
theorem Eqn.sub {n} {a b c d : Ser β} (h : Eqn n a b) (h' : Eqn n c d) : Eqn n (a - c) (b - d) := fun p hp => by rw [map_sub, map_sub, h p hp, h' p hp]
theorem Eqn.sum {n} {s : Finset κ} {f g : κ → Ser β} (h : ∀ i ∈ s, Eqn n (f i) (g i)) : Eqn n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := fun p hp => by
  rw [map_sum, map_sum]; exact sum_congr rfl fun i hi => h i hi p hp
theorem Eqn.mul {n} {a b c d : Ser β} (h : Eqn n a b) (h' : Eqn n c d) : Eqn n (a * c) (b * d) := fun p hp => by
  classical
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun q hq => ?_
  have e := HasAntidiagonal.mem_antidiagonal.mp hq
  have d : q.1.degree + q.2.degree = p.degree := by rw [← map_add, e]
  rw [h q.1 (by omega), h' q.2 (by omega)]
/-- a factor without constant term gains one degree -/
theorem Eqn.gain {n} {a c d : Ser β} (ha : constantCoeff a = 0) (h : Eqn n c d) : Eqn (n + 1) (a * c) (a * d) := fun p hp => by
  classical
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun q hq => ?_
  by_cases h0 : q.1 = 0
  · rw [h0, coeff_zero_eq_constantCoeff_apply, ha, zero_mul, zero_mul]
  have e := HasAntidiagonal.mem_antidiagonal.mp hq
  have d : q.1.degree + q.2.degree = p.degree := by rw [← map_add, e]
  have : q.1.degree ≠ 0 := fun h => h0 (Finsupp.degree_eq_zero_iff _ |>.mp h)
  rw [h q.2 (by omega)]
theorem Eqn.pow {n} {a b : Ser β} (h : Eqn n a b) (k : ℕ) : Eqn n (a ^ k) (b ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact Eqn.refl _ _
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem Eqn.prod {n} {s : Finset κ} {f g : κ → Ser β} (h : ∀ i ∈ s, Eqn n (f i) (g i)) : Eqn n (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eqn.refl _ _
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))
theorem eq_of_Eqn {a b : Ser β} (h : ∀ n, Eqn n a b) : a = b := MvPowerSeries.ext fun p => h (p.degree + 1) p (Nat.lt_succ_self _)

/-- **Fixed point of a formal contraction**, inside a set J closed under degreewise limits. -/
theorem exists_fix (T : (κ → Ser β) → κ → Ser β) (J : (κ → Ser β) → Prop) (j0 : J 0) (jT : ∀ a, J a → J (T a))
    (jc : ∀ a, (∀ n, ∃ b, J b ∧ ∀ i, Eqn n (a i) (b i)) → J a)
    (c : ∀ n a b, J a → J b → (∀ i, Eqn n (a i) (b i)) → ∀ i, Eqn (n + 1) (T a i) (T b i)) : ∃ a, J a ∧ T a = a := by
  set s : ℕ → κ → Ser β := fun n => T^[n] 0
  have sJ : ∀ n, J (s n) := fun n => by
    induction n with
    | zero => exact j0
    | succ n ih => simp only [s, Function.iterate_succ_apply']; exact jT _ ih
  have s1 : ∀ n i, Eqn n (s n i) (s (n + 1) i) := fun n => by
    induction n with
    | zero => exact fun i p hp => absurd hp (Nat.not_lt_zero _)
    | succ n ih => intro i; simp only [s, Function.iterate_succ_apply'] at ih ⊢; exact c n _ _ (sJ n) (by simpa only [s, Function.iterate_succ_apply'] using sJ (n + 1)) ih i
  have s2 : ∀ n k i, Eqn n (s n i) (s (n + k) i) := fun n k i => by
    induction k with
    | zero => exact Eqn.refl _ _
    | succ k ih => exact ih.trans ((s1 (n + k) i).mono (Nat.le_add_right _ _))
  let a : κ → Ser β := fun i p => coeff p (s (p.degree + 1) i)
  have as : ∀ n i, Eqn n (a i) (s n i) := fun n i p hp => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hp)
    exact s2 _ k i p (Nat.lt_succ_self _)
  have aJ : J a := jc a fun n => ⟨s n, sJ n, as n⟩
  refine ⟨a, aJ, funext fun i => eq_of_Eqn fun n => ?_⟩
  have := (c n a (s n) aJ (sJ n) (as n) i)
  refine (this.mono (Nat.le_succ n)).trans ?_
  have e : T (s n) = s (n + 1) := by simp only [s, Function.iterate_succ_apply']
  rw [e]; exact ((as (n + 1) i).mono (Nat.le_succ n)).symm

/-- norm bounds pass to degreewise limits -/
theorem nc_limit {P : (β →₀ ℕ) → ℝ≥0∞} {a : Ser β} {y : ℝ≥0∞} (h : ∀ n, ∃ b, nc P b ≤ y ∧ Eqn n a b) : nc P a ≤ y := by
  rw [nc, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  obtain ⟨b, hb, e⟩ := h (S.sup Finsupp.degree + 1)
  refine le_trans (le_of_eq (sum_congr rfl fun p hp => ?_)) ((ENNReal.sum_le_tsum (f := fun p => ‖coeff p b‖ₑ * P p) S).trans hb)
  rw [e p (Nat.lt_succ_of_le (Finset.le_sup (f := Finsupp.degree) hp))]

section matrix
variable {m : Type*} [Fintype m] [DecidableEq m]
/-- **Inverse of a matrix of series** close to a constant invertible matrix. -/
theorem exists_inv_mat {P : (β →₀ ℕ) → ℝ≥0∞} (hP : IsW P) (A : Matrix m m (Ser β)) (B0 : Matrix m m ℂ)
    (h0 : A.map constantCoeff * B0 = 1) {a b : ℝ≥0∞}
    (ha : ∀ i j, nc P (A i j - C (constantCoeff (A i j))) ≤ a) (hb : ∀ i j, ‖B0 i j‖ₑ ≤ b)
    (hs : 2 * (Fintype.card m : ℝ≥0∞) ^ 2 * a * b ≤ 1) :
    ∃ W : Matrix m m (Ser β), A * W = 1 ∧ W * A = 1 ∧ ∀ i j, nc P (W i j) ≤ 2 * Fintype.card m * b := by
  set n : ℝ≥0∞ := (Fintype.card m : ℝ≥0∞)
  set E : Matrix m m (Ser β) := fun i j => A i j - C (constantCoeff (A i j))
  have E0 : ∀ i j, constantCoeff (E i j) = 0 := fun i j => by simp [E]
  set A0 : Matrix m m (Ser β) := (A.map constantCoeff).map C
  set B : Matrix m m (Ser β) := B0.map C
  have AB : A0 * B = 1 := by
    have : (A.map constantCoeff * B0).map (C : ℂ →+* Ser β) = 1 := by rw [h0]; exact Matrix.map_one _ (map_zero _) (map_one _)
    rw [← this]; exact (Matrix.map_mul).symm
  have AE : A = A0 + E := Matrix.ext fun i j => by
    rw [Matrix.add_apply]; simp only [A0, E, Matrix.map_apply]; rw [add_sub_cancel]
  let T : (m × m → Ser β) → m × m → Ser β := fun w q => ∑ k, B q.1 k * ((1 : Matrix m m (Ser β)) k q.2 - ∑ l, E k l * w (l, q.2))
  obtain ⟨w, hw, fix⟩ := exists_fix T (fun w => ∀ q, nc P (w q) ≤ 2 * n * b) (fun q => by rw [Pi.zero_apply, nc_zero]; exact zero_le)
    (fun w hw q => by
      have t : ∀ k, nc P (B q.1 k * ((1 : Matrix m m (Ser β)) k q.2 - ∑ l, E k l * w (l, q.2))) ≤ b * ((if k = q.2 then 1 else 0) + n * (a * (2 * n * b))) := fun k => by
        refine (nc_mul hP _ _).trans (mul_le_mul' ?_ ((nc_sub _ _).trans (add_le_add ?_ ?_)))
        · simp only [B, Matrix.map_apply]; rw [nc_C hP]; exact hb _ _
        · rw [Matrix.one_apply]; split_ifs
          · rw [nc_one hP]
          · rw [nc_zero]
        · refine (nc_sum _ _).trans ((sum_le_sum fun l _ => (nc_mul hP _ _).trans (mul_le_mul' (ha k l) (hw _))).trans (le_of_eq ?_))
          rw [sum_const, card_univ, nsmul_eq_mul]
      refine (nc_sum _ _).trans ((sum_le_sum fun k _ => t k).trans ?_)
      rw [← mul_sum, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), sum_const, card_univ, nsmul_eq_mul]
      rcases isEmpty_or_nonempty m with hE | hN
      · exact hE.elim q.1
      have n1 : 1 ≤ n := by simp only [n]; exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := m))
      calc b * (1 + n * (n * (a * (2 * n * b)))) = b + (2 * n ^ 2 * a * b) * (n * b) := by ring
        _ ≤ n * b + 1 * (n * b) := add_le_add (le_mul_of_one_le_left' n1) (mul_le_mul' hs le_rfl)
        _ = _ := by ring)
    (fun w h q => nc_limit fun k => by obtain ⟨b, hb, e⟩ := h k; exact ⟨b q, hb q, e q⟩)
    (fun k w w' _ _ e q => Eqn.sum fun i _ => (Eqn.refl _ _).mul ((Eqn.refl _ _).sub (Eqn.sum fun l _ => Eqn.gain (E0 i l) (e _))))
  set W : Matrix m m (Ser β) := fun i j => w (i, j)
  have WE : W = B * (1 - E * W) := by
    refine Matrix.ext fun i j => ?_
    have := congrFun fix (i, j)
    simp only [Matrix.mul_apply, Matrix.sub_apply]; exact this.symm
  have r : A * W = 1 := by
    have : A0 * W = 1 - E * W := by
      calc _ = A0 * (B * (1 - E * W)) := by rw [← WE]
        _ = _ := by rw [← Matrix.mul_assoc, AB, Matrix.one_mul]
    rw [AE, Matrix.add_mul, this, sub_add_cancel]
  exact ⟨W, r, mul_eq_one_comm.mp r, fun i j => hw (i, j)⟩
end matrix

section implicit
variable [Fintype ι] [DecidableEq ι]

theorem const_prod {a : ι → Ser β} (h : ∀ i, constantCoeff (a i) = 0) {K : ι →₀ ℕ} (hK : K ≠ 0) : constantCoeff (∏ i, a i ^ K i) = 0 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hK
  rw [map_prod]; exact prod_eq_zero (mem_univ i) (by rw [map_pow, h, zero_pow (by simpa using hi)])

theorem split_prod (a : ι → Ser β) {K : ι →₀ ℕ} {i : ι} (hi : K i ≠ 0) : ∏ j, a j ^ K j = a i * ∏ j, a j ^ (K - Finsupp.single i 1 : ι →₀ ℕ) j := by
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun j => a j ^ (K - Finsupp.single i 1 : ι →₀ ℕ) j) (mem_univ i), ← mul_assoc]
  congr 1
  · rw [← pow_succ']; congr 1; simp; omega
  · refine prod_congr rfl fun j hj => ?_
    simp [(ne_of_mem_erase hj).symm]

/-- the second-order remainder as an operator -/
noncomputable def R2 {z : ι → Ser β} (hz : HasSubst z) {η : ι → Ser β} (hs : HasSubst (z + η)) : Ser ι →ₗ[ℂ] Ser β :=
  sb hs - sb hz - ∑ i, mulL (η i) ∘ₗ sb hz ∘ₗ D i
theorem R2_loc {z : ι → Ser β} (hz : HasSubst z) {η : ι → Ser β} (hs : HasSubst (z + η)) : Loc (R2 hz hs) :=
  ((Loc.sb hs).sub (Loc.sb hz)).sub (Loc.sum _ _ fun i => (Loc.mulL _).comp ((Loc.sb hz).comp (Loc.D i)))
theorem R2_apply {z : ι → Ser β} (hz : HasSubst z) {η : ι → Ser β} (hs : HasSubst (z + η)) (F : Ser ι) :
    R2 hz hs F = subst (z + η) F - subst z F - ∑ i, η i * subst z (D i F) := by
  simp only [R2, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply, mulL_apply, sb_apply]

theorem D_mono (i : ι) (K : ι →₀ ℕ) : D i (monomial K (1 : ℂ)) = (K i : ℂ) • monomial (K - Finsupp.single i 1) 1 := by
  rw [D_apply, ← MvPolynomial.coe_monomial, pderiv_coe, MvPolynomial.pderiv_monomial, MvPolynomial.coe_monomial, one_mul,
    ← map_smul, smul_eq_mul, mul_one]

theorem R2_contract {z : ι → Ser β} (z0 : ∀ i, constantCoeff (z i) = 0) {η η' : ι → Ser β} (h0 : ∀ i, constantCoeff (η i) = 0)
    (h0' : ∀ i, constantCoeff (η' i) = 0) (hz : HasSubst z) (hs : HasSubst (z + η)) (hs' : HasSubst (z + η')) {n : ℕ}
    (e : ∀ i, Eqn n (η i) (η' i)) (F : Ser ι) : Eqn (n + 1) (R2 hz hs F) (R2 hz hs' F) := fun p hp => by
  obtain ⟨S, hS⟩ := ((R2_loc hz hs).sub (R2_loc hz hs')).coeff_eq p
  have := hS F
  rw [LinearMap.sub_apply, map_sub] at this
  rw [← sub_eq_zero, this]
  refine sum_eq_zero fun K _ => ?_
  rw [LinearMap.sub_apply, map_sub, sub_eq_zero.mpr, mul_zero]
  have za : ∀ i, constantCoeff ((z + η) i) = 0 := fun i => by rw [Pi.add_apply, map_add, z0, h0, add_zero]
  have zb : ∀ i, constantCoeff ((z + η') i) = 0 := fun i => by rw [Pi.add_apply, map_add, z0, h0', add_zero]
  have val : ∀ {θ : ι → Ser β} (ht : HasSubst (z + θ)), R2 hz ht (monomial K 1) =
      ∏ i, (z + θ) i ^ K i - ∏ i, z i ^ K i - ∑ i, θ i * ((K i : ℂ) • ∏ j, z j ^ (K - Finsupp.single i 1 : ι →₀ ℕ) j) := fun {θ} ht => by
    simp only [R2, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply, mulL_apply, D_mono, LinearMap.map_smul, sb_mono, mul_smul_comm]
  by_cases hK : K.degree ≤ 1
  · -- both remainders vanish
    have van : ∀ {θ : ι → Ser β} (ht : HasSubst (z + θ)), R2 hz ht (monomial K 1) = 0 := fun {θ} ht => by
      rw [val ht]
      by_cases k0 : K = 0
      · subst k0; simp
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp k0
      have hi : K i ≠ 0 := by simpa using hi
      have ks : K = Finsupp.single i 1 := by
        have le : Finsupp.single i 1 ≤ K := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
        have d : (K - Finsupp.single i 1).degree + 1 = K.degree := by
          conv_rhs => rw [← tsub_add_cancel_of_le le, map_add]
          simp
        have := (Finsupp.degree_eq_zero_iff _).mp (show (K - Finsupp.single i 1).degree = 0 by omega)
        rw [← tsub_add_cancel_of_le le, this, zero_add]
      have pr : ∀ a : ι → Ser β, ∏ j, a j ^ K j = a i := fun a => by
        rw [split_prod a hi, ks, tsub_self]; simp
      rw [pr, pr, sum_eq_single i (fun j _ hj => by rw [ks]; simp [hj.symm]) (by simp), ks, tsub_self]; simp
    rw [van, van]
  · rw [val hs, val hs']
    have k0 : K ≠ 0 := fun h => hK (by rw [h]; simp)
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp k0
    have hi : K i ≠ 0 := by simpa using hi
    have lower : ∀ i, K i ≠ 0 → K - Finsupp.single i 1 ≠ 0 := fun i hi h => by
      have le : Finsupp.single i 1 ≤ K := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
      have : K = Finsupp.single i 1 := by rw [← tsub_add_cancel_of_le le, h, zero_add]
      exact hK (by rw [this]; simp)
    have e' : ∀ i, Eqn n ((z + η) i) ((z + η') i) := fun i => (Eqn.refl _ _).add (e i)
    refine (Eqn.sub (Eqn.sub ?_ (Eqn.refl _ _)) (Eqn.sum fun j _ => ?_)) p hp
    · rw [split_prod _ hi, split_prod _ hi]
      have a := Eqn.gain (za i) (Eqn.prod (s := univ) fun j _ => (e' j).pow ((K - Finsupp.single i 1 : ι →₀ ℕ) j))
      have b := Eqn.gain (const_prod zb (lower i hi)) (e' i)
      rw [mul_comm _ ((z + η) i), mul_comm _ ((z + η') i)] at b
      exact a.trans b
    · by_cases hj : K j = 0
      · simp only [hj, Nat.cast_zero, zero_smul, mul_zero]; exact Eqn.refl _ _
      · have b := Eqn.gain (a := (K j : ℂ) • ∏ l, z l ^ (K - Finsupp.single j 1 : ι →₀ ℕ) l)
          (by rw [smul_eq_C_mul, map_mul, const_prod z0 (lower j hj), mul_zero]) (e j)
        rw [mul_comm _ (η j), mul_comm _ (η' j)] at b; exact b

/-- the Jacobian matrix -/
noncomputable def Jac (v : ι → Ser ι) : Matrix ι ι (Ser ι) := fun l j => D j (v l)

/-- **The implicit function with bounds**: v(ζ+η) = v(ζ) + Δ. J is the inverse of the Jacobian of v. -/
theorem implicit {P : (β →₀ ℕ) → ℝ≥0∞} (hP : IsW P) {z : ι → Ser β} (z0 : ∀ i, constantCoeff (z i) = 0) {ρ ρ' y x : ℝ} {B : ℝ≥0∞}
    (h0 : 0 ≤ ρ') (hρ : 0 < ρ) (hy : 0 ≤ y) (h : ρ' + Fintype.card ι * y ≤ ρ) (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2)
    (hZ : ∀ K : ι →₀ ℕ, nc P (∏ i, z i ^ K i) ≤ B * Wn ρ' K) (v : ι → Ser ι) (J : Matrix ι ι (Ser ι))
    (hJ : Jac v * J = 1) {V c a : ℝ≥0∞} (hV : ∀ l, nc (Wn ρ) (v l) ≤ V) (hc : ∀ i l, nc (Wn ρ') (J i l) ≤ c)
    (Δ : ι → Ser β) (Δ0 : ∀ i, constantCoeff (Δ i) = 0) (hΔ : ∀ i, nc P (Δ i) ≤ a)
    (hs : Fintype.card ι * (B * c * (a + B * ENNReal.ofReal (2 ^ Fintype.card ι * (2 * x) ^ 2) * V)) ≤ ENNReal.ofReal (x * y)) :
    ∃ η : ι → Ser β, (∀ i, constantCoeff (η i) = 0) ∧ (∀ i, nc P (η i) ≤ ENNReal.ofReal (x * y)) ∧
      ∀ l, subst (z + η) (v l) = subst z (v l) + Δ l := by
  classical
  have hz : HasSubst z := hasSubst_of_constantCoeff_zero z0
  have hsub : ∀ {η : ι → Ser β}, (∀ i, constantCoeff (η i) = 0) → HasSubst (z + η) := fun h => hz.add (hasSubst_of_constantCoeff_zero h)
  set Jz : Matrix ι ι (Ser β) := fun i l => subst z (J i l)
  have cJ : ∀ i l, nc P (Jz i l) ≤ B * c := fun i l => by
    have := (Loc.sb hz).norm (P := P) (Q := Wn ρ') (B := B) (fun N => by rw [sb_mono]; exact hZ N) (J i l)
    rw [sb_apply] at this; exact this.trans (mul_le_mul' le_rfl (hc i l))
  let R : (ι → Ser β) → ι → Ser β := fun η l => subst (z + η) (v l) - subst z (v l) - ∑ i, η i * subst z (D i (v l))
  let T : (ι → Ser β) → ι → Ser β := fun η i => ∑ l, Jz i l * (Δ l - R η l)
  have R0 : ∀ η, (∀ i, constantCoeff (η i) = 0) → ∀ l, constantCoeff (R η l) = 0 := fun η hη l => by
    have c1 : ∀ {a : ι → Ser β}, (∀ i, constantCoeff (a i) = 0) → ∀ F : Ser ι, constantCoeff (subst a F) = constantCoeff F := fun {a} ha F => by
      have hh := hasSubst_of_constantCoeff_zero ha
      have : constantCoeff (subst a (F - C (constantCoeff F))) = 0 := constantCoeff_subst_eq_zero hh ha (by simp)
      rw [subst_sub hh, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at this
      exact this
    simp only [R, map_sub, map_sum, map_mul, hη, zero_mul, sum_const_zero, sub_zero]
    rw [c1 (fun i => by rw [Pi.add_apply, map_add, z0, hη, add_zero]), c1 z0, sub_self]
  obtain ⟨η, ⟨η0, ηb⟩, fix⟩ := exists_fix T (fun η => (∀ i, constantCoeff (η i) = 0) ∧ ∀ i, nc P (η i) ≤ ENNReal.ofReal (x * y))
    ⟨fun i => by simp, fun i => by rw [Pi.zero_apply, nc_zero]; exact zero_le⟩
    (fun η hη => ⟨fun i => by
        simp only [T, map_sum, map_mul, map_sub, Δ0, R0 η hη.1, sub_zero, mul_zero, sum_const_zero], fun i => by
        refine (nc_sum _ _).trans ((sum_le_sum fun l _ => (nc_mul hP _ _).trans (mul_le_mul' (cJ i l) ((nc_sub _ _).trans (add_le_add (hΔ l)
          ((taylor_two hP h0 hρ hy h x0 x1 hZ hη.2 hz (hsub hη.1) (v l)).trans (mul_le_mul' le_rfl (hV l))))))).trans (le_trans (le_of_eq ?_) hs))
        rw [sum_const, card_univ, nsmul_eq_mul]⟩)
    (fun η h => ⟨fun i => by
        obtain ⟨b, hb, e⟩ := h 1
        have := e i 0 (by simp)
        rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at this; rw [this]; exact hb.1 i,
      fun i => nc_limit fun k => by obtain ⟨b, hb, e⟩ := h k; exact ⟨b i, hb.2 i, e i⟩⟩)
    (fun n η η' hη hη' e i => Eqn.sum fun l _ => (Eqn.refl _ _).mul ((Eqn.refl _ _).sub (by
      have := R2_contract z0 hη.1 hη'.1 hz (hsub hη.1) (hsub hη'.1) e (v l)
      rwa [R2_apply, R2_apply] at this)))
  refine ⟨η, η0, ηb, fun l => ?_⟩
  have DJ : ∀ l k, ∑ i, subst z (D i (v l)) * Jz i k = if l = k then 1 else 0 := fun l k => by
    have := congrArg (fun M : Matrix ι ι (Ser ι) => subst z (M l k)) hJ
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← sb_apply hz, map_sum] at this
    simp only [sb_apply, subst_mul hz, Jac] at this
    rw [this]; split_ifs
    · exact subst_one' hz
    · exact subst_zero' hz
  have k : ∑ i, η i * subst z (D i (v l)) = Δ l - R η l := by
    calc _ = ∑ i, (∑ k, Jz i k * (Δ k - R η k)) * subst z (D i (v l)) := sum_congr rfl fun i _ => by rw [← congrFun fix i]
      _ = ∑ k, (∑ i, subst z (D i (v l)) * Jz i k) * (Δ k - R η k) := by
          simp only [sum_mul]; rw [sum_comm]; exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by rw [mul_comm, mul_assoc]
      _ = _ := by simp only [DJ, ite_mul, one_mul, zero_mul]; rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  have rr : R η l = subst (z + η) (v l) - subst z (v l) - ∑ i, η i * subst z (D i (v l)) := rfl
  rw [k] at rr
  have : subst (z + η) (v l) - subst z (v l) = Δ l := by
    calc _ = (subst (z + η) (v l) - subst z (v l) - (Δ l - R η l)) + Δ l - R η l := by abel
      _ = _ := by rw [← rr]; abel
  rw [← this]; abel
end implicit
end Treschev.N
#print axioms Treschev.N.exists_inv_mat
#print axioms Treschev.N.implicit
