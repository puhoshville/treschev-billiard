import Treschev.N.Table
import Treschev.N.LiftS
/-! # n dimensions: the adapted coordinates of a symmetric φ

m = (φ₋+φ₊)/(g(φ₋)+g(φ₊)), v(x) = m(x,x), ζ = v⁻¹∘m, G = γ(ζ) e. -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Formal inversion -/
theorem jac_solve {v : ι → Ser ι} {J : Matrix ι ι (Ser ι)} (hJ : Jac v * J = 1) {a : ι → Ser β} (ha : HasSubst a) (η : ι → Ser β) (R : ι → Ser β)
    (h : ∀ l, ∑ i, η i * subst a (D i (v l)) = R l) (i : ι) : η i = ∑ l, subst a (J i l) * R l := by
  have JD : J * Jac v = 1 := mul_eq_one_comm.mp hJ
  have k : ∀ j, ∑ l, subst a (J i l) * subst a (D j (v l)) = if i = j then 1 else 0 := fun j => by
    have := congrArg (fun M : Matrix ι ι (Ser ι) => subst a (M i j)) JD
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← sb_apply ha, map_sum] at this
    simp only [sb_apply, subst_mul ha, Jac] at this
    rw [this]; split_ifs
    · exact subst_one' ha
    · exact subst_zero' ha
  calc η i = ∑ j, η j * (if i = j then 1 else 0) := by simp
    _ = ∑ j, η j * ∑ l, subst a (J i l) * subst a (D j (v l)) := sum_congr rfl fun j _ => by rw [k]
    _ = ∑ l, subst a (J i l) * ∑ j, η j * subst a (D j (v l)) := by
        simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
    _ = _ := sum_congr rfl fun l _ => by rw [h]

/-- v∘a determines a -/
theorem inj_v {v : ι → Ser ι} {J : Matrix ι ι (Ser ι)} (hJ : Jac v * J = 1) {a b : ι → Ser β} (a0 : ∀ i, constantCoeff (a i) = 0)
    (b0 : ∀ i, constantCoeff (b i) = 0) (h : ∀ l, subst a (v l) = subst b (v l)) : a = b := by
  have ha := hasSubst_of_constantCoeff_zero a0
  set η := b - a
  have η0 : ∀ i, constantCoeff (η i) = 0 := fun i => by simp only [η, Pi.sub_apply, map_sub, a0, b0, sub_zero]
  have ab : a + η = b := add_sub_cancel _ _
  have hs : HasSubst (a + η) := by rw [ab]; exact hasSubst_of_constantCoeff_zero b0
  have hs0 : HasSubst (a + 0) := by rw [add_zero]; exact ha
  have R0 : ∀ l, R2 ha hs0 (v l) = 0 := fun l => by rw [R2_apply]; simp
  have e : ∀ i, η i = ∑ l, subst a (J i l) * -(R2 ha hs (v l)) := jac_solve hJ ha η _ fun l => by
    rw [R2_apply, ab, ← h]; abel
  have k : ∀ n i, Eqn n (η i) 0 := fun n => by
    induction n with
    | zero => exact fun i p hp => absurd hp (Nat.not_lt_zero _)
    | succ n ih =>
      intro i
      rw [e]
      have := Eqn.sum (n := n + 1) (s := univ) (f := fun l => subst a (J i l) * -(R2 ha hs (v l))) (g := fun l => subst a (J i l) * (0 - R2 ha hs0 (v l))) fun l _ =>
        (Eqn.refl _ _).mul (by rw [← zero_sub]; exact (Eqn.refl _ _).sub (R2_contract a0 η0 (fun _ => map_zero _) ha hs hs0 ih (v l)))
      simpa [R0] using this
  have : η = 0 := funext fun i => eq_of_Eqn fun n => k n i
  rw [← ab, this, add_zero]

/-- the equation v(ξ) = M has a formal solution -/
theorem solve_v {v : ι → Ser ι} (v0 : ∀ l, constantCoeff (v l) = 0) {J : Matrix ι ι (Ser ι)} (hJ : Jac v * J = 1) (M : ι → Ser β) (M0 : ∀ i, constantCoeff (M i) = 0) :
    ∃ ξ : ι → Ser β, (∀ i, constantCoeff (ξ i) = 0) ∧ ∀ l, subst ξ (v l) = M l := by
  have z0 : ∀ i, constantCoeff ((0 : ι → Ser β) i) = 0 := fun _ => map_zero _
  have hz : HasSubst (0 : ι → Ser β) := hasSubst_of_constantCoeff_zero z0
  have hsub : ∀ {η : ι → Ser β}, (∀ i, constantCoeff (η i) = 0) → HasSubst (0 + η) := fun h => hz.add (hasSubst_of_constantCoeff_zero h)
  have sv : ∀ l, subst (0 : ι → Ser β) (v l) = 0 := fun l => by
    have : subst (0 : ι → Ser β) (v l) = C (constantCoeff (v l)) := by
      ext p
      have := (Loc.sb hz).coeff_sum p (v l) {0} fun N hN => by
        rw [sb_mono]; simp only [Pi.zero_apply]; rw [prod_zero, ite_eq_right (by simpa using hN), map_zero, mul_zero]
      rw [sb_apply] at this
      rw [this, sum_singleton, sb_mono]; simp only [Pi.zero_apply]; rw [prod_zero, ite_eq_left rfl]
      classical
      rw [coeff_C, coeff_one]; simp
    rw [this, v0, map_zero]
  let R : (ι → Ser β) → ι → Ser β := fun η l => subst (0 + η) (v l) - subst 0 (v l) - ∑ i, η i * subst 0 (D i (v l))
  let T : (ι → Ser β) → ι → Ser β := fun η i => ∑ l, subst (0 : ι → Ser β) (J i l) * (M l - R η l)
  have R0 : ∀ η, (∀ i, constantCoeff (η i) = 0) → ∀ l, constantCoeff (R η l) = 0 := fun η hη l => by
    simp only [R, map_sub, map_sum, map_mul, hη, zero_mul, sum_const_zero, sub_zero]
    rw [const_subst (fun i => by rw [Pi.add_apply, map_add, z0, hη, add_zero]), const_subst z0, sub_self]
  obtain ⟨η, η0, fix⟩ := exists_fix T (fun η => ∀ i, constantCoeff (η i) = 0) (fun i => by simp)
    (fun η hη i => by simp only [T, map_sum, map_mul, map_sub, M0, R0 η hη, sub_zero, mul_zero, sum_const_zero])
    (fun η h i => by
      obtain ⟨b, hb, e⟩ := h 1
      have := e i 0 (by simp)
      rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at this; rw [this]; exact hb i)
    (fun n η η' hη hη' e i => Eqn.sum fun l _ => (Eqn.refl _ _).mul ((Eqn.refl _ _).sub (by
      have := R2_contract z0 hη hη' hz (hsub hη) (hsub hη') e (v l)
      rwa [R2_apply, R2_apply] at this)))
  refine ⟨η, η0, fun l => ?_⟩
  have DJ : ∀ l k, ∑ i, subst (0 : ι → Ser β) (D i (v l)) * subst 0 (J i k) = if l = k then 1 else 0 := fun l k => by
    have := congrArg (fun M : Matrix ι ι (Ser ι) => subst (0 : ι → Ser β) (M l k)) hJ
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← sb_apply hz, map_sum] at this
    simp only [sb_apply, subst_mul hz, Jac] at this
    rw [this]; split_ifs
    · exact subst_one' hz
    · exact subst_zero' hz
  have k : ∑ i, η i * subst (0 : ι → Ser β) (D i (v l)) = M l - R η l := by
    calc _ = ∑ i, (∑ k, subst (0 : ι → Ser β) (J i k) * (M k - R η k)) * subst 0 (D i (v l)) := sum_congr rfl fun i _ => by rw [← congrFun fix i]
      _ = ∑ k, (∑ i, subst (0 : ι → Ser β) (D i (v l)) * subst 0 (J i k)) * (M k - R η k) := by
          simp only [sum_mul]; rw [sum_comm]; exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by rw [mul_comm, mul_assoc]
      _ = _ := by simp only [DJ, ite_mul, one_mul, zero_mul]; rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  have rr : R η l = subst (0 + η) (v l) - subst 0 (v l) - ∑ i, η i * subst 0 (D i (v l)) := rfl
  rw [k, sv, zero_add, sub_zero] at rr
  have := eq_sub_iff_add_eq.mp rr
  rw [← this]; abel

/-- F ↦ F∘v is invertible -/
theorem inv_v {v : ι → Ser ι} (v0 : ∀ l, constantCoeff (v l) = 0) {J : Matrix ι ι (Ser ι)} (hJ : Jac v * J = 1) :
    ∃ u : ι → Ser ι, (∀ i, constantCoeff (u i) = 0) ∧ (∀ l, subst u (v l) = X l) ∧ ∀ l, subst v (u l) = X l := by
  obtain ⟨u, u0, hu⟩ := solve_v v0 hJ (X : ι → Ser ι) fun _ => constantCoeff_X _
  have hu' := hasSubst_of_constantCoeff_zero u0
  have hv := hasSubst_of_constantCoeff_zero v0
  refine ⟨u, u0, hu, fun l => ?_⟩
  refine congrFun (inj_v hJ (a := fun l => subst v (u l)) (b := X) (fun l => by rw [const_subst v0, u0]) (fun _ => constantCoeff_X _) fun l => ?_) l
  rw [subst_self, ← subst_comp_subst_apply hu' hv, hu, subst_X hv]; rfl

/-- a product of N factors without constant terms has order |N| -/
theorem ord_prod {u : ι → Ser β} (u0 : ∀ i, constantCoeff (u i) = 0) (n : ℕ) (N : ι →₀ ℕ) (h : N.degree = n) : Eqn n (∏ i, u i ^ N i) 0 := by
  induction n generalizing N with
  | zero => exact fun p hp => absurd hp (Nat.not_lt_zero _)
  | succ n ih =>
    have n0 : N ≠ 0 := fun h0 => by rw [h0] at h; simp at h
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp n0
    have hi : N i ≠ 0 := by simpa using hi
    have le : Finsupp.single i 1 ≤ N := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have d : (N - Finsupp.single i 1).degree + 1 = N.degree := by
      conv_rhs => rw [← tsub_add_cancel_of_le le, map_add]
      simp
    rw [split_prod u hi]
    have := Eqn.gain (u0 i) (ih (N - Finsupp.single i 1) (by omega))
    rwa [mul_zero] at this

/-! ### Signs in n variables, restriction to the diagonal -/
def ev1 (ε : ι → ℤˣ) (i : ι) : ℂ := ((ε i : ℤ) : ℂ)
omit [Fintype ι] [DecidableEq ι] in
theorem ev1_sq (ε : ι → ℤˣ) (i) : ev1 ε i * ev1 ε i = 1 := ev_sq ε (Sum.inl i)
/-- a parity argument on coefficients -/
theorem parity {a : ℂ} {N : ι →₀ ℕ} {l : Option ι} (h : ∀ ε : ι → ℤˣ, (∏ i, ev1 ε i ^ N i) * a = (l.elim 1 (ev1 ε)) * a) (ha : a ≠ 0) :
    ∃ κ : ι →₀ ℕ, N = κ + κ + l.elim 0 (fun l => Finsupp.single l 1) := by
  have k : ∀ i, (-1 : ℂ) ^ N i = l.elim 1 fun l => if l = i then -1 else 1 := fun i => by
    have := mul_right_cancel₀ ha (h fun j => if j = i then -1 else 1)
    rw [prod_eq_single i (fun j _ hj => by simp [ev1, hj]) (by simp)] at this
    rcases l with _ | l
    · simpa [ev1] using this
    · by_cases hl : l = i <;> simpa [ev1, hl] using this
  have k2 : ∀ i, N i % 2 = (l.elim 0 (fun l => Finsupp.single l 1) : ι →₀ ℕ) i := fun i => by
    have := k i
    rcases Nat.mod_two_eq_zero_or_one (N i) with e | e
    · rw [(Nat.even_iff.mpr e).neg_one_pow] at this
      rcases l with _ | l
      · simpa using e
      · have ne : l ≠ i := fun hl => by simp [hl] at this; norm_num at this
        simp [e, ne]
    · rw [(Nat.odd_iff.mpr e).neg_one_pow] at this
      rcases l with _ | l
      · simp at this; norm_num at this
      · have eq : l = i := by by_contra hl; simp [hl] at this; norm_num at this
        simp [e, eq]
  refine ⟨Finsupp.mapRange (fun k => k / 2) rfl N, Finsupp.ext fun i => ?_⟩
  have := k2 i
  simp only [Finsupp.add_apply, Finsupp.mapRange_apply]; omega

omit [DecidableEq ι] in
theorem coeff_sg1 (ε : ι → ℤˣ) (F : Ser ι) (N) : coeff N (rescale (ev1 ε) F) = (∏ i, ev1 ε i ^ N i) * coeff N F := by
  rw [coeff_rescale, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
theorem sqr_iff (F : Ser ι) : Sqr F ↔ ∀ ε, rescale (ev1 ε) F = F := by
  constructor
  · intro h ε; ext N; rw [coeff_sg1]
    by_cases hN : ∃ s : ι →₀ ℕ, N = s + s
    · obtain ⟨s, rfl⟩ := hN
      rw [prod_eq_one fun i _ => ?_, one_mul]
      rw [Finsupp.add_apply, ← two_mul, pow_mul, sq, ev1_sq, one_pow]
    · rw [h N fun s hs => hN ⟨s, hs⟩, mul_zero]
  · intro h N hN
    by_contra ha
    obtain ⟨κ, hκ⟩ := parity (l := none) (N := N) (a := coeff N F) (fun ε => by rw [← coeff_sg1, h]; simp) ha
    exact hN κ (by simpa using hκ)

theorem hs_fd : HasSubst (fun s : ι ⊕ ι => (X (s.elim id id) : Ser ι)) := hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
/-- z = w = x -/
noncomputable def fd (F : Ser (ι ⊕ ι)) : Ser ι := subst (fun s : ι ⊕ ι => (X (s.elim id id) : Ser ι)) F
theorem fd_mul (F G : Ser (ι ⊕ ι)) : fd (F * G) = fd F * fd G := subst_mul hs_fd F G
theorem fd_C (c : ℂ) : fd (C c : Ser (ι ⊕ ι)) = C c := by rw [fd, subst_C]
theorem fd_const (F : Ser (ι ⊕ ι)) : constantCoeff (fd F) = constantCoeff F := const_subst (fun _ => constantCoeff_X _) F
theorem fd_sub (F G : Ser (ι ⊕ ι)) : fd (F - G) = fd F - fd G := subst_sub hs_fd F G
theorem fd_add (F G : Ser (ι ⊕ ι)) : fd (F + G) = fd F + fd G := subst_add hs_fd F G
theorem fd_subst {a : ι → Ser (ι ⊕ ι)} (h : HasSubst a) (F : Ser ι) : fd (subst a F) = subst (fun i => fd (a i)) F := subst_comp_subst_apply h hs_fd F
theorem fd_mono (p : (ι →₀ ℕ) × (ι →₀ ℕ)) : fd (monomial (jk p) 1) = monomial (p.1 + p.2) 1 := by
  rw [fd, ← sb_apply hs_fd, sb_mono, Fintype.prod_sum_type, ← prod_mul_distrib, ← mono_prod]
  exact prod_congr rfl fun i _ => by simp [jk, pow_add]
theorem jk_surj (N : ι ⊕ ι →₀ ℕ) : ∃ p, N = jk p := ⟨Finsupp.sumFinsuppAddEquivProdFinsupp N, (AddEquiv.symm_apply_apply _ _).symm⟩
theorem coeff_fd (F : Ser (ι ⊕ ι)) (N : ι →₀ ℕ) : coeff N (fd F) = ∑ p ∈ antidiagonal N, coeff (jk p) F := by
  have inj : Function.Injective (jk (ι := ι)) := fun a b h => jk_inj.mp h
  have t : ∀ p, coeff N (sb hs_fd (monomial (jk p) (1 : ℂ))) = if p ∈ antidiagonal N then 1 else 0 := fun p => by
    rw [sb_apply]; change coeff N (fd _) = _
    rw [fd_mono, coeff_monomial]; simp only [HasAntidiagonal.mem_antidiagonal, eq_comm]
  have := (Loc.sb hs_fd).coeff_sum N F ((antidiagonal N).map ⟨_, inj⟩) fun M hM => by
    obtain ⟨p, rfl⟩ := jk_surj M
    rw [t, ite_eq_right fun hp => hM (mem_map.mpr ⟨p, hp, rfl⟩), mul_zero]
  rw [sb_apply, sum_map] at this
  rw [fd, this]; exact sum_congr rfl fun p hp => by rw [Function.Embedding.coeFn_mk, t, ite_eq_left hp, mul_one]
theorem nc_fd (ρ : ℝ) (F : Ser (ι ⊕ ι)) : nc (Wn ρ) (fd F) ≤ nc (Wb ρ) F := by
  have := (Loc.sb hs_fd).norm (P := Wn ρ) (Q := Wb ρ) (B := 1) (fun N => by
    obtain ⟨p, rfl⟩ := jk_surj N
    rw [sb_apply]; change nc _ (fd _) ≤ _
    rw [fd_mono, nc_monomial, enorm_one, one_mul, one_mul, Wn, Wb]; simp [jk]) F
  rwa [one_mul, sb_apply] at this
theorem fd_sg (ε : ι → ℤˣ) (F : Ser (ι ⊕ ι)) : fd (sg ε F) = rescale (ev1 ε) (fd F) := by
  ext N; rw [coeff_sg1, coeff_fd, coeff_fd, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [sg, coeff_rescale, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type, ← prod_mul_distrib, ← HasAntidiagonal.mem_antidiagonal.mp hp]
  congr 1; exact prod_congr rfl fun i _ => by simp [jk, pow_add, ev, ev1]

/-! ### The frame -/
variable {mu : ι → ℂ} (hm : ∀ i, mu i ≠ 0) (φ : ι → Ser (ι ⊕ ι))
noncomputable def yp (i : ι) : Ser (ι ⊕ ι) := rot hm (φ i)
noncomputable def ym (i : ι) : Ser (ι ⊕ ι) := (rot hm).symm (φ i)
noncomputable def mz (l : ι) : Ser (ι ⊕ ι) := mm (ym hm φ) (yp hm φ) l
noncomputable def Gz : Ser (ι ⊕ ι) := GG (ym hm φ) (yp hm φ)
noncomputable def vv (l : ι) : Ser ι := fd (mz hm φ l)
noncomputable def gam : Ser ι := fd (Gz hm φ)

variable {φ} (h0 : ∀ i, constantCoeff (φ i) = 0) (hφ : Sm φ)
include h0
omit [Fintype ι] [DecidableEq ι] in
theorem yp0 (i) : constantCoeff (yp hm φ i) = 0 := by rw [yp, rot_apply, const_rescale, h0]
omit [Fintype ι] [DecidableEq ι] in
theorem ym0 (i) : constantCoeff (ym hm φ i) = 0 := by rw [ym, rot_symm, const_rescale, h0]
theorem mz0 (l) : constantCoeff (mz hm φ l) = 0 := mm_zero (ym0 hm h0) (yp0 hm h0) l
theorem vv0 (l) : constantCoeff (vv hm φ l) = 0 := by rw [vv, fd_const, mz0 hm h0]
theorem Gz0 : constantCoeff (Gz hm φ) = 2 := GG_zero (ym0 hm h0) (yp0 hm h0)
theorem gam0 : constantCoeff (gam hm φ) = 2 := by rw [gam, fd_const, Gz0 hm h0]

/-- a ring automorphism given by a substitution acts on m and G through φ₋, φ₊ -/
theorem mz_sw (hφ : Sm φ) (l) : sw (mz hm φ l) = mz hm φ l := by
  rw [sw_apply, mz, mm_map (fun _ => constantCoeff_X _) (ym0 hm h0) (yp0 hm h0)]
  have a : (fun i => subst (fun s : ι ⊕ ι => (X s.swap : Ser (ι ⊕ ι))) (ym hm φ i)) = yp hm φ := funext fun i => by
    rw [← sw_apply, ym, sw_rot_symm, hφ.sw]; rfl
  have b : (fun i => subst (fun s : ι ⊕ ι => (X s.swap : Ser (ι ⊕ ι))) (yp hm φ i)) = ym hm φ := funext fun i => by
    rw [← sw_apply, yp, sw_rot, hφ.sw]; rfl
  rw [a, b, mm, mm, add_comm, show GG (yp hm φ) (ym hm φ) = GG (ym hm φ) (yp hm φ) from add_comm _ _]
theorem Gz_sw (hφ : Sm φ) : sw (Gz hm φ) = Gz hm φ := by
  rw [sw_apply, Gz, GG_map (fun _ => constantCoeff_X _) (ym0 hm h0) (yp0 hm h0)]
  have a : (fun i => subst (fun s : ι ⊕ ι => (X s.swap : Ser (ι ⊕ ι))) (ym hm φ i)) = yp hm φ := funext fun i => by
    rw [← sw_apply, ym, sw_rot_symm, hφ.sw]; rfl
  have b : (fun i => subst (fun s : ι ⊕ ι => (X s.swap : Ser (ι ⊕ ι))) (yp hm φ i)) = ym hm φ := funext fun i => by
    rw [← sw_apply, yp, sw_rot, hφ.sw]; rfl
  rw [a, b]; exact add_comm _ _
omit h0 in
/-- g is even -/
theorem gs_even {α : Type*} (ε : ι → ℤˣ) {y : ι → Ser α} (h : ∀ i, constantCoeff (y i) = 0) : subst (fun i => C (ev1 ε i) * y i) (gs : Ser ι) = subst y gs := by
  have h1 : ∀ i, constantCoeff (C (ev1 ε i) * y i) = 0 := fun i => by rw [map_mul, h, mul_zero]
  have e : (subst (fun i => C (ev1 ε i) * y i) (gs : Ser ι)) ^ 2 = (subst y gs) ^ 2 := by
    rw [subst_gs_sq h1, subst_gs_sq h]; congr 1
    exact sum_congr rfl fun i _ => by rw [mul_pow, ← map_pow, sq (ev1 ε i), ev1_sq, map_one, one_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e | e
  · exact e
  · have := congrArg constantCoeff e
    rw [map_neg, const_subst h1, const_subst h, gs_zero] at this; norm_num at this
omit h0 in
theorem sg_yp (hφ : Sm φ) (ε : ι → ℤˣ) (i) : sg ε (yp hm φ i) = C (ev1 ε i) * yp hm φ i := by
  rw [yp, sg_rot, hφ.sg, map_mul, RingEquiv.eq_symm_apply .. |>.mp (rot_C hm _).symm]; rfl
omit h0 in
theorem sg_ym (hφ : Sm φ) (ε : ι → ℤˣ) (i) : sg ε (ym hm φ i) = C (ev1 ε i) * ym hm φ i := by
  rw [ym, sg_rot_symm, hφ.sg, rot_symm_C_mul]; rfl
theorem Gz_sg (hφ : Sm φ) (ε : ι → ℤˣ) : sg ε (Gz hm φ) = Gz hm φ := by
  have k : ∀ {y : ι → Ser (ι ⊕ ι)}, (∀ i, constantCoeff (y i) = 0) → (∀ i, sg ε (y i) = C (ev1 ε i) * y i) → sg ε (subst y (gs : Ser ι)) = subst y gs := fun {y} hy hs => by
    have e : (fun s => rescale (ev ε) (y s)) = fun i => C (ev1 ε i) * y i := funext hs
    rw [sg, rescale_subst _ (hasSubst_of_constantCoeff_zero hy) (hasSubst_of_constantCoeff_zero fun i => by rw [const_rescale, hy]), e, gs_even ε hy]
  rw [Gz, GG, map_add, k (ym0 hm h0) (sg_ym hm hφ ε), k (yp0 hm h0) (sg_yp hm hφ ε)]
theorem mz_mul (l) : mz hm φ l * Gz hm φ = ym hm φ l + yp hm φ l := by
  rw [mz, mm, mul_assoc]; exact (congrArg _ (MvPowerSeries.inv_mul_cancel _ (by rw [GG_zero (ym0 hm h0) (yp0 hm h0)]; norm_num))).trans (mul_one _)
theorem mz_sg (hφ : Sm φ) (ε : ι → ℤˣ) (l) : sg ε (mz hm φ l) = C (ev1 ε l) * mz hm φ l := by
  have ne : Gz hm φ ≠ 0 := fun h => by have := Gz0 hm h0; rw [h, map_zero] at this; norm_num at this
  refine mul_right_cancel₀ ne ?_
  have := congrArg (sg ε) (mz_mul hm h0 l)
  rw [map_mul, Gz_sg hm h0 hφ, map_add, sg_ym hm hφ, sg_yp hm hφ] at this
  rw [this, mul_assoc, mz_mul hm h0, mul_add]
theorem vv_sg (hφ : Sm φ) (ε : ι → ℤˣ) (l) : rescale (ev1 ε) (vv hm φ l) = C (ev1 ε l) * vv hm φ l := by
  rw [vv, ← fd_sg, mz_sg hm h0 hφ, fd_mul, fd_C]; try rfl

omit h0 in
theorem scale_subst {α : Type*} (c : ι → ℂ) {a : ι → Ser α} (a0 : ∀ i, constantCoeff (a i) = 0) (F : Ser ι) :
    subst (fun i => C (c i) * a i) F = subst a (rescale c F) := by
  have ha := hasSubst_of_constantCoeff_zero a0
  rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X _) ha]
  congr 1; funext s
  rw [Pi.smul_apply', subst_smul ha, subst_X ha]; exact (smul_eq_C_mul _ _).symm

omit h0 in
/-- the coefficient conditions of `Adapted` from symmetries -/
theorem adapted_of {ζ : ι → Ser (ι ⊕ ι)} {e : Ser (ι ⊕ ι)} (hz : Sm ζ) (zd : ∀ l, fd (ζ l) = X l) (es : sw e = e) (eg : ∀ ε, sg ε e = e) (ed : fd e = 1) :
    Adapted ζ e := by
  have sws : ∀ p : (ι →₀ ℕ) × (ι →₀ ℕ), swe (jk p) = jk p.swap := fun p => by
    ext s; rw [swe_apply]; rcases s with s | s <;> simp [jk]
  have cs : ∀ (ε : ι → ℤˣ) (F : Ser (ι ⊕ ι)) p, coeff (jk p) (sg ε F) = (∏ i, ev1 ε i ^ (p.1 + p.2) i) * coeff (jk p) F := fun ε F p => by
    rw [sg, coeff_rescale, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type, ← prod_mul_distrib]
    congr 1; exact prod_congr rfl fun i _ => by simp [jk, pow_add, ev, ev1]
  refine ⟨fun l p => ?_, fun l N h p hp => ?_, fun l N => ?_, fun p => ?_, fun N h p hp => ?_, fun N => ?_⟩
  · rw [← sws, ← coeff_sw, hz.sw]
  · by_contra ha
    obtain ⟨κ, hκ⟩ := parity (l := some l) (N := p.1 + p.2) (a := coeff (jk p) (ζ l)) (fun ε => by rw [← cs, hz.sg, coeff_C_mul]; rfl) ha
    exact h κ (by rw [← HasAntidiagonal.mem_antidiagonal.mp hp, hκ, two_nsmul]; rfl)
  · rw [← coeff_fd, zd, coeff_X]
  · rw [← sws, ← coeff_sw, es]
  · by_contra ha
    obtain ⟨κ, hκ⟩ := parity (l := none) (N := p.1 + p.2) (a := coeff (jk p) e) (fun ε => by rw [← cs, eg]; simp) ha
    exact h κ (by rw [← HasAntidiagonal.mem_antidiagonal.mp hp, hκ, two_nsmul]; simp)
  · rw [← coeff_fd, ed, coeff_one]

/-- ζ and e belong to φ -/
structure IsFr (φ : ι → Ser (ι ⊕ ι)) (ζ : ι → Ser (ι ⊕ ι)) (e : Ser (ι ⊕ ι)) : Prop where
  z0 : ∀ l, constantCoeff (ζ l) = 0
  hv : ∀ l, subst ζ (vv hm φ l) = mz hm φ l
  he : e * subst ζ (gam hm φ) = Gz hm φ

/-- **Every solution ζ of v(ζ) = m is adapted.** -/
theorem frame_adapted (hφ : Sm φ) {J : Matrix ι ι (Ser ι)} (hJ : Jac (vv hm φ) * J = 1) {ζ : ι → Ser (ι ⊕ ι)} {e : Ser (ι ⊕ ι)} (h : IsFr hm φ ζ e) : Adapted ζ e := by
  have hz := hasSubst_of_constantCoeff_zero h.z0
  have s1 : ∀ i, sw (ζ i) = ζ i := fun i => by
    refine congrFun (inj_v hJ (a := fun i => sw (ζ i)) (b := ζ) (fun i => by rw [sw_apply, const_subst (fun _ => constantCoeff_X _), h.z0]) h.z0 fun l => ?_) i
    rw [← sw_subst hz, h.hv, mz_sw hm h0 hφ]
  have s2 : ∀ ε i, sg ε (ζ i) = C (ev1 ε i) * ζ i := fun ε i => by
    have c0 : ∀ i, constantCoeff (sg ε (ζ i)) = 0 := fun i => by rw [sg, const_rescale, h.z0]
    refine congrFun (inj_v hJ (a := fun i => sg ε (ζ i)) (b := fun i => C (ev1 ε i) * ζ i) c0 (fun i => by rw [map_mul, h.z0, mul_zero]) fun l => ?_) i
    rw [scale_subst _ h.z0, vv_sg hm h0 hφ, C_mul_subst hz, h.hv, ← mz_sg hm h0 hφ, ← h.hv]
    exact (rescale_subst _ hz (hasSubst_of_constantCoeff_zero c0) _).symm
  have s3 : ∀ l, fd (ζ l) = X l := fun l => by
    refine congrFun (inj_v hJ (a := fun i => fd (ζ i)) (b := X) (fun i => by rw [fd_const, h.z0]) (fun _ => constantCoeff_X _) fun l => ?_) l
    rw [← fd_subst hz, h.hv, subst_self]; rfl
  have ne : subst ζ (gam hm φ) ≠ 0 := fun hh => by
    have := const_subst h.z0 (gam hm φ); rw [hh, gam0 hm h0, map_zero] at this; norm_num at this
  have g1 : ∀ ε, rescale (ev1 ε) (gam hm φ) = gam hm φ := fun ε => by rw [gam, ← fd_sg, Gz_sg hm h0 hφ]
  refine adapted_of ⟨s1, s2⟩ s3 (mul_right_cancel₀ ne ?_) (fun ε => mul_right_cancel₀ ne ?_) ?_
  · have := congrArg sw h.he
    rw [sw_mul, sw_subst hz, funext s1, Gz_sw hm h0 hφ] at this
    rw [this, h.he]
  · have := congrArg (sg ε) h.he
    have r : sg ε (subst ζ (gam hm φ)) = subst ζ (gam hm φ) := by
      rw [sg, rescale_subst _ hz (hasSubst_of_constantCoeff_zero fun i => by rw [const_rescale, h.z0])]
      rw [show (fun s => rescale (ev ε) (ζ s)) = fun i => C (ev1 ε i) * ζ i from funext (s2 ε), scale_subst _ h.z0, g1]
    rw [map_mul, r, Gz_sg hm h0 hφ] at this
    rw [this, h.he]
  · have := congrArg fd h.he
    rw [fd_mul, fd_subst hz, funext s3, subst_self] at this
    have ng : gam hm φ ≠ 0 := fun hh => by have := gam0 hm h0; rw [hh, map_zero] at this; norm_num at this
    exact mul_right_cancel₀ ng (by rw [one_mul]; exact this)

/-- the frame exists -/
theorem frame_exists {J : Matrix ι ι (Ser ι)} (hJ : Jac (vv hm φ) * J = 1) : ∃ ζ e, IsFr hm φ ζ e := by
  obtain ⟨ζ, z0, hz⟩ := solve_v (vv0 hm h0) hJ (mz hm φ) (mz0 hm h0)
  refine ⟨ζ, Gz hm φ * (subst ζ (gam hm φ))⁻¹, z0, hz, ?_⟩
  rw [mul_assoc, MvPowerSeries.inv_mul_cancel _ (by rw [const_subst z0, gam0 hm h0]; norm_num), mul_one]
omit h0 in
theorem frame_unique {J : Matrix ι ι (Ser ι)} (hJ : Jac (vv hm φ) * J = 1) {ζ ζ' : ι → Ser (ι ⊕ ι)} {e : Ser (ι ⊕ ι)} (h : IsFr hm φ ζ e)
    (z0 : ∀ l, constantCoeff (ζ' l) = 0) (hv : ∀ l, subst ζ' (vv hm φ l) = mz hm φ l) : ζ' = ζ :=
  inj_v hJ z0 h.z0 fun l => by rw [hv, h.hv]

/-- **Every even series is F∘v with F even.** -/
theorem sur_v (hφ : Sm φ) {J : Matrix ι ι (Ser ι)} (hJ : Jac (vv hm φ) * J = 1) {Q : Ser ι} (hQ : Sqr Q) :
    ∃ F : Ser ι, Sqr F ∧ subst (vv hm φ) F = Q ∧ ∀ n, Eqn n Q 0 → Eqn n F 0 := by
  obtain ⟨u, u0, hu, hu'⟩ := inv_v (vv0 hm h0) hJ
  have us := hasSubst_of_constantCoeff_zero u0
  have vs := hasSubst_of_constantCoeff_zero (vv0 hm h0)
  refine ⟨subst u Q, (sqr_iff _).mpr fun ε => ?_, ?_, fun n hn => ?_⟩
  · have c0 : ∀ i, constantCoeff (rescale (ev1 ε) (u i)) = 0 := fun i => by rw [const_rescale, u0]
    have s : (fun i => rescale (ev1 ε) (u i)) = fun i => C (ev1 ε i) * u i := inj_v hJ c0 (fun i => by rw [map_mul, u0, mul_zero]) fun l => by
      rw [scale_subst _ u0, vv_sg hm h0 hφ, subst_mul us, subst_C, hu, ← rescale_subst _ us (hasSubst_of_constantCoeff_zero c0), hu]
      rw [rescale_eq_subst, subst_X (HasSubst.smul_X _), Pi.smul_apply', smul_eq_C_mul]
    rw [rescale_subst _ us (hasSubst_of_constantCoeff_zero c0), s, scale_subst _ u0, (sqr_iff Q).mp hQ]
  · rw [subst_comp_subst_apply us vs, funext hu', subst_self]; rfl
  · intro p hp
    rw [map_zero]
    obtain ⟨A, hA⟩ := (Loc.sb us).coeff_eq p
    rw [← sb_apply us, hA]
    refine sum_eq_zero fun N _ => ?_
    by_cases hN : N.degree < n
    · rw [hn N hN, map_zero, zero_mul]
    · have : Eqn N.degree (∏ i, u i ^ N i) 0 := ord_prod u0 N.degree N rfl
      rw [sb_mono, this p (by omega), map_zero, mul_zero]
end Treschev.N
#print axioms Treschev.N.frame_adapted
#print axioms Treschev.N.frame_exists
#print axioms Treschev.N.sur_v
