import Treschev.N.Full
/-! # n dimensions: leading order — the linear part of the equation at φ = z + w, F = 1 + ∑ f_i x_i² -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
section gen
variable {β ι : Type*}
theorem eqn_iff {n : ℕ} {a b : Ser β} : Eqn n a b ↔ Eqn n (a - b) 0 := by
  constructor
  · intro h p hp; rw [map_sub, h p hp, sub_self, map_zero]
  · intro h p hp; have := h p hp; rwa [map_sub, map_zero, sub_eq_zero] at this
theorem eqn_one {a b : Ser β} (h : constantCoeff a = constantCoeff b) : Eqn 1 a b := fun p hp => by
  have : p = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
  rw [this, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h]
theorem Eqn.mul0 {m n : ℕ} {a b : Ser β} (ha : Eqn m a 0) (hb : Eqn n b 0) : Eqn (m + n) (a * b) 0 := fun p hp => by
  classical
  rw [coeff_mul, map_zero]
  refine sum_eq_zero fun q hq => ?_
  have e := HasAntidiagonal.mem_antidiagonal.mp hq
  have d : q.1.degree + q.2.degree = p.degree := by rw [← map_add, e]
  by_cases h : q.1.degree < m
  · rw [ha q.1 h, map_zero, zero_mul]
  · rw [hb q.2 (by omega), map_zero, mul_zero]
theorem Eqn.mul1 {m n : ℕ} {a a' b : Ser β} (ha : Eqn m a a') (hb : Eqn n b 0) : Eqn (m + n) (a * b) (a' * b) := by
  rw [eqn_iff, ← sub_mul]; exact (eqn_iff.mp ha).mul0 hb
theorem Eqn.sq0 {a : Ser β} (h : constantCoeff a = 0) : Eqn 2 (a ^ 2) 0 := by
  have : Eqn 1 a 0 := eqn_one (by rw [h, map_zero])
  rw [sq]; exact this.mul0 this

variable [Fintype ι]
theorem prod_lead {n : ℕ} (n1 : 1 ≤ n) {a b : ι → Ser β} (a0 : ∀ i, constantCoeff (a i) = 0) (b0 : ∀ i, constantCoeff (b i) = 0) (h : ∀ i, Eqn n (a i) (b i)) (k : ℕ)
    (N : ι →₀ ℕ) (hN : N.degree = k) : Eqn (n + k - 1) (∏ i, a i ^ N i) (∏ i, b i ^ N i) := by
  classical
  induction k generalizing N with
  | zero => rw [(Finsupp.degree_eq_zero_iff _).mp hN]; simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero]; exact Eqn.refl _ _
  | succ k ih =>
    have n0 : N ≠ 0 := fun h0 => by rw [h0] at hN; simp at hN
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp n0
    have hi : N i ≠ 0 := by simpa using hi
    have le : Finsupp.single i 1 ≤ N := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have d : (N - Finsupp.single i 1).degree + 1 = N.degree := by
      conv_rhs => rw [← tsub_add_cancel_of_le le, map_add]
      simp
    rw [split_prod a hi, split_prod b hi, show n + (k + 1) - 1 = n + k by omega]
    refine ((h i).mul1 (ord_prod a0 k _ (by omega))).trans ?_
    have := Eqn.gain (b0 i) (ih (N - Finsupp.single i 1) (by omega))
    rwa [show n + k - 1 + 1 = n + k by omega] at this
theorem subst_lead {n k : ℕ} (n1 : 1 ≤ n) {a b : ι → Ser β} (a0 : ∀ i, constantCoeff (a i) = 0) (b0 : ∀ i, constantCoeff (b i) = 0) (h : ∀ i, Eqn n (a i) (b i))
    {F : Ser ι} (hF : Eqn k F 0) : Eqn (n + k - 1) (subst a F) (subst b F) := fun p hp => by
  classical
  have ha := hasSubst_of_constantCoeff_zero a0
  have hb := hasSubst_of_constantCoeff_zero b0
  obtain ⟨A, hA⟩ := ((Loc.sb ha).sub (Loc.sb hb)).coeff_eq p
  have := hA F
  rw [LinearMap.sub_apply, sb_apply, sb_apply, map_sub] at this
  rw [← sub_eq_zero, this]
  refine sum_eq_zero fun N _ => ?_
  by_cases hN : N.degree < k
  · rw [hF N hN, map_zero, zero_mul]
  · rw [LinearMap.sub_apply, map_sub, sb_mono, sb_mono, prod_lead n1 a0 b0 h _ N rfl p (by omega), sub_self, mul_zero]

theorem D_X (i j : β) [DecidableEq β] : D i (X j : Ser β) = if i = j then 1 else 0 := by
  ext N; rw [coeff_D, coeff_X]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, coeff_one]
    by_cases hN : N = 0
    · subst hN; simp
    · rw [ite_eq_right hN, ite_eq_right (fun e => hN (by simpa using e)), zero_mul]
  · rw [ite_eq_right h, map_zero, ite_eq_right, zero_mul]
    intro e; have := DFunLike.congr_fun e i
    simp [Finsupp.single_apply, Ne.symm h] at this
theorem D_C (i : β) (c : ℂ) : D i (C c : Ser β) = 0 := by
  classical
  ext N; rw [coeff_D, coeff_C, ite_eq_right, zero_mul, map_zero]
  intro e; have := DFunLike.congr_fun e i; simp at this
theorem D_Cmul (i : β) (c : ℂ) (F : Ser β) : D i (C c * F) = C c * D i F := by rw [D_mul, D_C, mul_zero, add_zero]
theorem resc_X (a : β → ℂ) (i : β) : rescale a (X i : Ser β) = C (a i) * X i := by
  classical
  ext N; rw [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

theorem resc_C (a : β → ℂ) (c : ℂ) : rescale a (C c : Ser β) = C c := by
  classical
  ext N; rw [coeff_rescale, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp
omit [Fintype ι] in
theorem subst_sum' {κ : Type*} {a : ι → Ser β} (ha : HasSubst a) (s : Finset κ) (F : κ → Ser ι) : subst a (∑ i ∈ s, F i) = ∑ i ∈ s, subst a (F i) := by
  rw [← sb_apply ha, map_sum]; exact sum_congr rfl fun i _ => sb_apply ha _

/-! ### the function g and the variables m, G -/
variable [DecidableEq ι]
theorem gs_three : Eqn 3 (gs : Ser ι) (1 - C (1 / 2) * ∑ i, X i ^ 2) := by
  have c : constantCoeff ((gs : Ser ι) + 1) ≠ 0 := by rw [map_add, gs_zero, map_one]; norm_num
  have e : (gs : Ser ι) - 1 = -(((gs : Ser ι) + 1)⁻¹ * ∑ i, X i ^ 2) := by
    have h := MvPowerSeries.inv_mul_cancel _ c
    have : ((gs : Ser ι) + 1) * (gs - 1) = -∑ i, X i ^ 2 := by linear_combination gs_sq (ι := ι)
    calc _ = ((gs : Ser ι) + 1)⁻¹ * (((gs : Ser ι) + 1) * (gs - 1)) := by rw [← mul_assoc, h, one_mul]
      _ = _ := by rw [this, mul_neg]
  have o : Eqn 2 (∑ i, X i ^ 2 : Ser ι) 0 := by
    have := Eqn.sum (s := univ) (f := fun i => (X i ^ 2 : Ser ι)) (g := fun _ => 0) fun i _ => Eqn.sq0 (constantCoeff_X i)
    simpa using this
  have i1 : Eqn 1 ((gs : Ser ι) + 1)⁻¹ (C (1 / 2)) := eqn_one (by rw [constantCoeff_inv, map_add, gs_zero, map_one, constantCoeff_C]; norm_num)
  have := (Eqn.refl 3 (1 : Ser ι)).sub (i1.mul1 o)
  have e2 : (gs : Ser ι) = 1 - ((gs : Ser ι) + 1)⁻¹ * ∑ i, X i ^ 2 := by linear_combination e
  rwa [← e2] at this
variable {y y' : ι → Ser β} (h : ∀ i, constantCoeff (y i) = 0) (h' : ∀ i, constantCoeff (y' i) = 0)
include h in
theorem gs_three' : Eqn 3 (subst y (gs : Ser ι)) (1 - C (1 / 2) * ∑ i, y i ^ 2) := by
  have hs := hasSubst_of_constantCoeff_zero h
  have := gs_three.subst_right h
  rw [subst_sub hs, subst_one' hs, subst_mul hs, subst_C, subst_sum' hs] at this
  simpa only [subst_pow hs, subst_X hs] using this
omit [DecidableEq ι] in
include h in
theorem sq_ord : Eqn 2 (∑ i, y i ^ 2) 0 := by
  have := Eqn.sum (s := univ) (f := fun i => (y i ^ 2)) (g := fun _ => 0) fun i _ => Eqn.sq0 (h i)
  simpa using this
include h h'
theorem GG_three : Eqn 3 (GG y y') (C 2 - C (1 / 2) * (∑ i, y i ^ 2 + ∑ i, y' i ^ 2)) := by
  have := (gs_three' h).add (gs_three' h')
  have e : (1 : Ser β) - C (1 / 2) * ∑ i, y i ^ 2 + (1 - C (1 / 2) * ∑ i, y' i ^ 2) = C 2 - C (1 / 2) * (∑ i, y i ^ 2 + ∑ i, y' i ^ 2) := by
    rw [show (C (2 : ℂ) : Ser β) = 1 + 1 by rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]]; ring
  rwa [e] at this
theorem GG_two : Eqn 2 (GG y y') (C 2) := by
  have o := (Eqn.refl 2 (C (1 / 2 : ℂ) : Ser β)).mul ((sq_ord h).add (sq_ord h'))
  have := ((GG_three h h').mono (by norm_num)).trans ((Eqn.refl 2 (C (2 : ℂ))).sub o)
  simpa using this
theorem mm_three (l : ι) : Eqn 3 (mm y y' l) (C (1 / 2) * (y l + y' l)) := by
  have i : Eqn 2 (GG y y')⁻¹ (C (1 / 2)) := by
    have := (GG_two h h').inv (by rw [GG_zero h h']; norm_num) (by rw [constantCoeff_C]; norm_num)
    have e : (C (2 : ℂ) : Ser β)⁻¹ = C (1 / 2) := by
      rw [MvPowerSeries.inv_eq_iff_mul_eq_one (by rw [constantCoeff_C]; norm_num), ← map_mul]; norm_num
    rwa [e] at this
  rw [mm, mul_comm (C _)]; exact Eqn.gain (by rw [map_add, h, h', add_zero]) i
end gen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- quadratic part of F -/
def Bs (f : ι → ℂ) (F : Ser ι) : Prop := Eqn 3 F (1 + ∑ i, C (f i) * X i ^ 2)
theorem SF_three {f : ι → ℂ} {F : Ser ι} (hF : Bs f F) :
    Eqn 3 (SF F) (C 2 - C (1 / 2) * (∑ i, X (Sum.inl i) ^ 2 + ∑ i, X (Sum.inr i) ^ 2) + ∑ i, C (f i / 2) * (X (Sum.inl i) + X (Sum.inr i)) ^ 2) := by
  set y : ι → Ser (ι ⊕ ι) := fun i => X (Sum.inl i)
  set y' : ι → Ser (ι ⊕ ι) := fun i => X (Sum.inr i)
  have h : ∀ i, constantCoeff (y i) = 0 := X0 _
  have h' : ∀ i, constantCoeff (y' i) = 0 := X0 _
  have hs := hasSubst_of_constantCoeff_zero (mm_zero h h')
  set Q := ∑ i, C (f i / 4) * (y i + y' i) ^ 2
  set R := C (1 / 2) * (∑ i, y i ^ 2 + ∑ i, y' i ^ 2)
  have a : Eqn 3 (subst (mm y y') F) (1 + Q) := by
    have := hF.subst_right (mm_zero h h')
    rw [subst_add hs, subst_one' hs, subst_sum' hs] at this
    simp only [subst_mul hs, subst_C, subst_pow hs, subst_X hs] at this
    refine this.trans ((Eqn.refl _ _).add (Eqn.sum fun i _ => ?_))
    have := (Eqn.refl 3 (C (f i) : Ser (ι ⊕ ι))).mul ((mm_three h h' i).pow 2)
    have e : (C (f i) : Ser (ι ⊕ ι)) * (C (1 / 2) * (y i + y' i)) ^ 2 = C (f i / 4) * (y i + y' i) ^ 2 := by
      rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul]; congr 2; ring
    rwa [e] at this
  have Q2 : Eqn 2 Q 0 := by
    have := Eqn.sum (s := univ) (f := fun i => C (f i / 4) * (y i + y' i) ^ 2) (g := fun i => C (f i / 4) * 0) fun i _ => (Eqn.refl 2 _).mul (Eqn.sq0 (by rw [map_add, h, h', add_zero]))
    simpa using this
  have R2 : Eqn 2 R 0 := by
    have := (Eqn.refl 2 (C (1 / 2 : ℂ) : Ser (ι ⊕ ι))).mul ((sq_ord h).add (sq_ord h')); rwa [add_zero, mul_zero] at this
  refine ((GG_three h h').mul a).trans ?_
  have e : (C 2 - R) * (1 + Q) = (C 2 - R + ∑ i, C (f i / 2) * (y i + y' i) ^ 2) - R * Q := by
    have : ∑ i, C (f i / 2) * (y i + y' i) ^ 2 = C 2 * Q := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← map_mul]; congr 2; ring
    rw [this]; ring
  rw [e]
  have := (Eqn.refl 3 (C 2 - R + ∑ i, C (f i / 2) * (y i + y' i) ^ 2)).sub ((R2.mul0 Q2).mono (by norm_num : 3 ≤ 2 + 2))
  rwa [sub_zero] at this

theorem D_sq {β : Type*} (r : β) (a : Ser β) : D r (a ^ 2) = C 2 * (a * D r a) := by
  rw [sq, D_mul, show (C (2 : ℂ) : Ser β) = 1 + 1 by rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]]; ring
/-- the gradient of S at first order -/
theorem DSF_two {f : ι → ℂ} {F : Ser ι} (hF : Bs f F) (r : ι ⊕ ι) :
    Eqn 2 (D r (SF F)) (C (f (r.elim id id)) * (X (Sum.inl (r.elim id id)) + X (Sum.inr (r.elim id id))) - X r) := by
  have := (SF_three hF).D r
  rw [map_add, map_sub, D_C, D_Cmul, map_add, map_sum, map_sum, map_sum, zero_sub] at this
  simp only [D_Cmul, D_sq, map_add, D_X] at this
  have h2 : ∀ c : ℂ, (C c : Ser (ι ⊕ ι)) = C (c / 2) * C 2 := fun c => by rw [← map_mul]; congr 1; ring
  have h3 : (C (1 / 2) * C 2 : Ser (ι ⊕ ι)) = 1 := by rw [← map_mul]; norm_num
  rcases r with j | j
  · simp only [Sum.inl.injEq, reduceCtorEq, ite_false, mul_zero, add_zero, mul_ite, mul_one, sum_ite_eq, mem_univ, ite_true, sum_const_zero] at this
    simp only [Sum.elim_inl, id]
    rw [h2 (f j)]
    refine this.trans (Eq.subst (motive := fun z => Eqn 2 _ z) ?_ (Eqn.refl _ _))
    linear_combination (-X (Sum.inl j)) * h3
  · simp only [Sum.inr.injEq, reduceCtorEq, ite_false, mul_zero, zero_add, mul_ite, mul_one, sum_ite_eq, mem_univ, ite_true, sum_const_zero] at this
    simp only [Sum.elim_inr, id]
    rw [h2 (f j)]
    refine this.trans (Eq.subst (motive := fun z => Eqn 2 _ z) ?_ (Eqn.refl _ _))
    linear_combination (-X (Sum.inr j)) * h3

/-- first order Taylor formula in orders -/
theorem lin_sub {β : Type*} {f : ι → ℂ} {F : Ser ι} (hF : Bs f F) {n : ℕ} (n1 : 1 ≤ n) {a ω : ι ⊕ ι → Ser β} (a0 : ∀ s, constantCoeff (a s) = 0) (o : ∀ s, Eqn n (ω s) 0) (r : ι ⊕ ι) :
    Eqn (n + 1) (subst (a + ω) (D r (SF F))) (subst a (D r (SF F)) + (C (f (r.elim id id)) * (ω (Sum.inl (r.elim id id)) + ω (Sum.inr (r.elim id id))) - ω r)) := by
  have o0 : ∀ s, constantCoeff (ω s) = 0 := fun s => by rw [((o s).mono n1).const (n := 0), map_zero]
  have b0 : ∀ s, constantCoeff ((a + ω) s) = 0 := fun s => by rw [Pi.add_apply, map_add, a0, o0, add_zero]
  have ha := hasSubst_of_constantCoeff_zero a0
  have hb := hasSubst_of_constantCoeff_zero b0
  set j := r.elim id id
  set l : Ser (ι ⊕ ι) := C (f j) * (X (Sum.inl j) + X (Sum.inr j)) - X r
  have R := subst_lead (n := n) n1 b0 a0 (fun s => by have := (Eqn.refl n (a s)).add (o s); rwa [add_zero] at this) (eqn_iff.mp (DSF_two hF r))
  rw [show n + 2 - 1 = n + 1 by omega, subst_sub hb, subst_sub ha] at R
  have e : ∀ {c : ι ⊕ ι → Ser β}, HasSubst c → subst c l = C (f j) * (c (Sum.inl j) + c (Sum.inr j)) - c r := fun {c} hc => by
    simp only [l]; rw [subst_sub hc, subst_mul hc, subst_C, subst_add hc, subst_X hc, subst_X hc, subst_X hc]
  have := R.add (Eqn.refl (n + 1) (subst (a + ω) l))
  rw [sub_add_cancel, e hb] at this
  change Eqn _ _ (subst a (D r (SF F)) - subst a l + _) at this
  rw [e ha] at this
  refine this.trans (Eq.subst (motive := fun z => Eqn (n + 1) _ z) ?_ (Eqn.refl _ _))
  simp only [Pi.add_apply]; ring

section
variable {lam : ι → ℂ} (hl : ∀ i, lam i ≠ 0)
/-- the diagonal symbol of the linearized operator -/
noncomputable def dv (lam f : ι → ℂ) (i : ι) (p : ι ⊕ ι →₀ ℕ) : ℂ := f i * (pw lam (wt p) + (pw lam (wt p))⁻¹ + 2) - 2
/-- **The linear part of the equation is diagonal in monomials.** -/
theorem err_lead {f : ι → ℂ} {F : Ser ι} (hF : Bs f F) {n : ℕ} (n1 : 1 ≤ n) {φ u : ι → Ser (ι ⊕ ι)} (h0 : ∀ i, constantCoeff (φ i) = 0) (hu : ∀ i, Eqn n (u i) 0)
    (i : ι) (p : ι ⊕ ι →₀ ℕ) (hp : p.degree = n) :
    coeff p (Err hl (SF F) (φ + u) i) = coeff p (Err hl (SF F) φ i) + dv lam f i p * coeff p (u i) := by
  have u1 : ∀ i, Eqn n (mi hl u i) 0 := fun i => by have := (hu i).rescale (lamv lam)⁻¹; rwa [map_zero] at this
  have u2 : ∀ i, Eqn n (pl hl u i) 0 := fun i => by have := (hu i).rescale (lamv lam); rwa [map_zero] at this
  have A := lin_sub hF n1 (a := el (mi hl φ) φ) (ω := el (mi hl u) u) (by rintro (s | s); exacts [mi0 hl φ h0 s, h0 s]) (by rintro (s | s); exacts [u1 s, hu s]) (Sum.inr i)
  have B := lin_sub hF n1 (a := el φ (pl hl φ)) (ω := el u (pl hl u)) (by rintro (s | s); exacts [h0 s, pl0 hl φ h0 s]) (by rintro (s | s); exacts [hu s, u2 s]) (Sum.inl i)
  have e1 : el (mi hl φ) φ + el (mi hl u) u = el (mi hl (φ + u)) (φ + u) := by
    funext s; rcases s with s | s
    · exact (map_add (rot hl).symm _ _).symm
    · rfl
  have e2 : el φ (pl hl φ) + el u (pl hl u) = el (φ + u) (pl hl (φ + u)) := by
    funext s; rcases s with s | s
    · rfl
    · exact (map_add (rot hl) _ _).symm
  rw [e1] at A
  rw [e2] at B
  have := (A.add B) p (by omega)
  rw [Err, this, Err]
  simp only [map_add, map_sub, coeff_C_mul, el, Sum.elim_inl, Sum.elim_inr, id, mi, pl, coeff_rot, coeff_rot_symm, dv]
  ring

/-! ### averages -/
/-- the symbol of the average -/
noncomputable def nv (lam : ι → ℂ) : ι ⊕ ι → ℂ := Sum.elim (fun i => 1 + lam i) fun i => 1 + (lam i)⁻¹
noncomputable def Mt (lam : ι → ℂ) (t : ι →₀ ℕ) : ℂ := 2 * (((jk (t, t)).prod fun s k => nv lam s ^ k) * pp t)
theorem Mt_ne {lam : ι → ℂ} (hl : ∀ i, lam i ≠ 0) (h : ∀ i, lam i ≠ -1) (t) : Mt lam t ≠ 0 := by
  refine mul_ne_zero two_ne_zero (mul_ne_zero (prod_ne_zero_iff.mpr fun s _ => pow_ne_zero _ ?_) (by exact_mod_cast (pp_pos t).ne'))
  rcases s with i | i
  · exact fun e => h i (by simp only [nv, Sum.elim_inl] at e; linear_combination e)
  · intro e; simp only [nv, Sum.elim_inr] at e
    have hi := hl i; field_simp at e
    exact h i (by linear_combination e)

/-- φ = z + w + higher order terms -/
def Nrm (φ : ι → Ser (ι ⊕ ι)) : Prop := ∀ i, Eqn 2 (φ i) (X (Sum.inl i) + X (Sum.inr i))
omit [Fintype ι] [DecidableEq ι] in
theorem Nrm.h0 {φ : ι → Ser (ι ⊕ ι)} (h : Nrm φ) (i) : constantCoeff (φ i) = 0 := by
  rw [(h i).const (n := 1), map_add, constantCoeff_X, constantCoeff_X, add_zero]

theorem avg_lead {φ : ι → Ser (ι ⊕ ι)} (hφ : Nrm φ) {k : ℕ} {Δ : Ser ι} (hs : Sqr Δ) (hΔ : Eqn k Δ 0) (t : ι →₀ ℕ) (ht : 2 * t.degree = k) :
    coeff (jk (t, t)) (subst (el φ (pl hl φ)) (SF Δ)) = Mt lam t * coeff (t + t) Δ := by
  have h0 := hφ.h0
  have h1 := pl0 hl φ h0
  have m0 := mm_zero h0 h1
  have md : ∀ l, constantCoeff (model (ι := ι) l) = 0 := model_adapted.const
  have hmd := hasSubst_of_constantCoeff_zero md
  have r0 : ∀ l, constantCoeff (rescale (nv lam) (model (ι := ι) l)) = 0 := fun l => by rw [const_rescale, md]
  have e : ∀ l, Eqn 2 (mm φ (pl hl φ) l) (rescale (nv lam) (model l)) := fun l => by
    refine ((mm_three h0 h1 l).mono (by norm_num)).trans ?_
    have a : Eqn 2 (pl hl φ l) (rescale (lamv lam) (X (Sum.inl l) + X (Sum.inr l))) := (hφ l).rescale _
    have := (Eqn.refl 2 (C (1 / 2 : ℂ) : Ser (ι ⊕ ι))).mul ((hφ l).add a)
    refine this.trans (Eq.subst (motive := fun z => Eqn 2 _ z) ?_ (Eqn.refl _ _))
    rw [model, map_mul, map_add, map_add, resc_X, resc_X, resc_X, resc_X, resc_C]
    simp only [nv, lamv, Sum.elim_inl, Sum.elim_inr, map_add, map_one]; ring
  have Mk : Eqn k (subst (mm φ (pl hl φ)) Δ) 0 := by
    have := hΔ.subst_right m0; rwa [subst_zero' (hasSubst_of_constantCoeff_zero m0)] at this
  have a1 := (eqn_one (a := GG φ (pl hl φ)) (b := C 2) (by rw [GG_zero h0 h1, constantCoeff_C])).mul1 Mk
  have a2 := (Eqn.refl (2 + k - 1) (C (2 : ℂ) : Ser (ι ⊕ ι))).mul (subst_lead (n := 2) (by norm_num) m0 r0 e hΔ)
  have dg : (jk (t, t)).degree = k := by rw [jk_deg, ht]
  have := SF_apply Δ h0 h1
  rw [el, this, a1 _ (by omega), a2 _ (by omega), coeff_C_mul, ← rescale_subst _ hmd (hasSubst_of_constantCoeff_zero r0), coeff_rescale, ← one_mul (subst model Δ), avg_series model_adapted hs, sum_Iic,
    sum_eq_zero fun s hs' => ?_, add_zero, P_diag model_adapted, Mt]
  · ring
  · have lt := Finset.mem_Iio.mp hs'
    have : s.degree < t.degree := by
      have := Finsupp.degree_mono lt.le
      refine lt_of_le_of_ne this fun e => lt.ne ?_
      have e1 : t - s = 0 := by
        rw [← Finsupp.degree_eq_zero_iff]
        have : (t - s + s).degree = t.degree := by rw [tsub_add_cancel_of_le lt.le]
        rw [map_add] at this; omega
      exact le_antisymm lt.le (tsub_eq_zero_iff_le.mp e1)
    rw [hΔ (s + s) (by rw [map_add]; omega), map_zero, mul_zero]

/-- without averages in degree n+1 the error has no resonant terms in degree n -/
theorem res_lead {φ : ι → Ser (ι ⊕ ι)} (hφ : Nrm φ) (Sf : Ser (ι ⊕ ι)) {n : ℕ} (hE : ∀ i, Eqn n (Err hl Sf φ i) 0)
    (ha : ∀ t : ι →₀ ℕ, 2 * t.degree = n + 1 → coeff (jk (t, t)) (subst (el φ (pl hl φ)) Sf) = 0) (a : ι ⊕ ι) (p : ι ⊕ ι →₀ ℕ) (hp : p.degree = n) (hw : wt p = -chi a) :
    coeff p (Err hl Sf φ (a.elim id id)) = 0 := by
  obtain ⟨t, ht⟩ := wt_res hw
  have dt : 2 * t.degree = n + 1 := by rw [← jk_deg, ← ht, map_add, hp]; simp
  have nn := noether hl Sf φ hφ.h0 a t
  rw [ha t dt, mul_zero, map_sum] at nn
  have k : ∀ i, coeff (jk (t, t)) (Err hl Sf φ i * EF a (φ i)) = coeff p (Err hl Sf φ i) * if a.elim id id = i then 1 else 0 := fun i => by
    have d : Eqn 1 (D a (φ i)) (C (if a.elim id id = i then 1 else 0)) := by
      refine ((hφ i).D a).trans (Eq.subst (motive := fun z => Eqn 1 _ z) ?_ (Eqn.refl _ _))
      rw [map_add, D_X, D_X]; rcases a with a | a <;> by_cases h : a = i <;> simp [h]
    have := d.mul1 (hE i)
    rw [EF, mul_left_comm, mul_comm (Err hl Sf φ i), ← ht, add_comm p, X, coeff_add_monomial_mul, one_mul, this p (by omega), coeff_C_mul, mul_comm]
  simp only [k, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true] at nn
  exact nn
end
end Treschev.N
#print axioms Treschev.N.err_lead
#print axioms Treschev.N.avg_lead
#print axioms Treschev.N.res_lead
