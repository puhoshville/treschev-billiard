import Treschev.N.Formal
/-! # n dimensions: uniqueness and reality of F -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section
variable {lam : ι → ℂ} (hl : ∀ i, lam i ≠ 0)

theorem SF_sub (F F' : Ser ι) : SF (F - F') = SF F - SF F' := by
  have := SF_add (F - F') F'; rw [sub_add_cancel] at this; rw [this, add_sub_cancel_right]
theorem SF_zero : SF (0 : Ser ι) = 0 := by rw [SF, subst_zero' (hasSubst_of_constantCoeff_zero (mm_zero (X0 _) (X0 _))), mul_zero]

/-- second order Taylor formula in orders -/
theorem taylor_ord {β κ : Type*} [Fintype κ] [DecidableEq κ] {a ω : κ → Ser β} (a0 : ∀ s, constantCoeff (a s) = 0) {k : ℕ} (k1 : 1 ≤ k) (o : ∀ s, Eqn k (ω s) 0) (T : Ser κ) :
    Eqn (2 * k) (subst (a + ω) T) (subst a T + ∑ s, ω s * subst a (D s T)) := by
  have o0 : ∀ s, constantCoeff (ω s) = 0 := fun s => by rw [((o s).mono k1).const (n := 0), map_zero]
  have b0 : ∀ s, constantCoeff ((a + ω) s) = 0 := fun s => by rw [Pi.add_apply, map_add, a0, o0, add_zero]
  have ha := hasSubst_of_constantCoeff_zero a0
  have hb := hasSubst_of_constantCoeff_zero b0
  have key : ∀ N : κ →₀ ℕ, Eqn (2 * k) (R2 ha hb (monomial N 1)) 0 := fun N => by
    -- induction on N through the product rule
    have mulr : ∀ F G : Ser κ, Eqn (2 * k) (R2 ha hb F) 0 → Eqn (2 * k) (R2 ha hb G) 0 → Eqn (2 * k) (R2 ha hb (F * G)) 0 := fun F G hF hG => by
      have dF : Eqn k (subst (a + ω) F - subst a F) 0 := eqn_iff.mp (Eqn.subst_left hb ha (fun s => by have := (Eqn.refl k (a s)).add (o s); rwa [add_zero] at this) F)
      have dG : Eqn k (subst (a + ω) G - subst a G) 0 := eqn_iff.mp (Eqn.subst_left hb ha (fun s => by have := (Eqn.refl k (a s)).add (o s); rwa [add_zero] at this) G)
      have e : R2 ha hb (F * G) = R2 ha hb F * subst a G + subst a F * R2 ha hb G + (subst (a + ω) F - subst a F) * (subst (a + ω) G - subst a G) := by
        simp only [R2_apply, D_mul, subst_mul hb, subst_mul ha, subst_add ha, mul_add, sum_add_distrib]
        have e1 : ∑ i, ω i * (subst a F * subst a (D i G)) = subst a F * ∑ i, ω i * subst a (D i G) := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
        have e2 : ∑ i, ω i * (subst a G * subst a (D i F)) = subst a G * ∑ i, ω i * subst a (D i F) := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
        rw [e1, e2]; ring
      rw [e]
      have := ((hF.mul (Eqn.refl _ (subst a G))).add ((Eqn.refl _ (subst a F)).mul hG)).add ((dF.mul0 dG).mono (by omega))
      simpa using this
    have one : Eqn (2 * k) (R2 ha hb 1) 0 := by
      have : R2 ha hb (1 : Ser κ) = 0 := by
        rw [R2_apply, subst_one' ha, subst_one' hb, sub_self, zero_sub, neg_eq_zero]
        refine sum_eq_zero fun i _ => ?_
        have : D i (1 : Ser κ) = 0 := by have := D_C i (1 : ℂ); rwa [map_one] at this
        rw [this, subst_zero' ha, mul_zero]
      rw [this]; exact Eqn.refl _ _
    have var : ∀ j, Eqn (2 * k) (R2 ha hb (X j)) 0 := fun j => by
      have : R2 ha hb (X j : Ser κ) = 0 := by
        rw [R2_apply, subst_X ha, subst_X hb, Pi.add_apply, add_sub_cancel_left, sub_eq_zero]
        rw [sum_eq_single j (fun i _ h => by rw [D_X, ite_eq_right h, subst_zero' ha, mul_zero]) (fun h => absurd (mem_univ _) h), D_X, ite_eq_left rfl, subst_one' ha, mul_one]
      rw [this]; exact Eqn.refl _ _
    rw [← mono_prod]
    have pw : ∀ j n, Eqn (2 * k) (R2 ha hb (X j ^ n)) 0 := fun j n => by
      induction n with
      | zero => rw [pow_zero]; exact one
      | succ n ih => rw [pow_succ]; exact mulr _ _ ih (var j)
    have : ∀ s : Finset κ, Eqn (2 * k) (R2 ha hb (∏ i ∈ s, X i ^ N i)) 0 := fun s => by
      induction s using Finset.induction_on with
      | empty => rw [prod_empty]; exact one
      | insert j s hj ih => rw [prod_insert hj]; exact mulr _ _ (pw _ _) ih
    exact this univ
  have : Eqn (2 * k) (R2 ha hb T) 0 := fun p hp => by
    obtain ⟨A, hA⟩ := (R2_loc ha hb).coeff_eq p
    rw [hA, map_zero]; exact sum_eq_zero fun N _ => by rw [key N p hp, map_zero, mul_zero]
  rw [R2_apply] at this
  refine eqn_iff.mpr ?_
  rwa [← sub_sub]

/-- if the error is of order k, a change of φ of order k changes the averages only in order 2k -/
theorem avg_var {S : Ser (ι ⊕ ι)} {φ u : ι → Ser (ι ⊕ ι)} (h0 : ∀ i, constantCoeff (φ i) = 0) {k : ℕ} (k1 : 1 ≤ k) (o : ∀ i, Eqn k (u i) 0) (hE : ∀ i, Eqn k (Err hl S φ i) 0)
    (t : ι →₀ ℕ) (ht : 2 * t.degree < 2 * k) :
    coeff (jk (t, t)) (subst (el (φ + u) (pl hl (φ + u))) S) = coeff (jk (t, t)) (subst (el φ (pl hl φ)) S) := by
  have w0 : ∀ s, constantCoeff (el φ (pl hl φ) s) = 0 := by rintro (s | s); exacts [h0 s, pl0 hl φ h0 s]
  have o' : ∀ s, Eqn k (el u (pl hl u) s) 0 := by
    rintro (s | s)
    · exact o s
    · have := (o s).rescale (lamv lam); rwa [map_zero] at this
  have e2 : el φ (pl hl φ) + el u (pl hl u) = el (φ + u) (pl hl (φ + u)) := by
    funext s; rcases s with s | s
    · rfl
    · exact (map_add (rot hl) _ _).symm
  have T := taylor_ord w0 k1 o' S (jk (t, t)) (by rw [jk_deg]; exact ht)
  rw [e2] at T
  rw [T, map_add, add_eq_left, Fintype.sum_sum_type, map_add]
  have second : coeff (jk (t, t)) (∑ i, el u (pl hl u) (Sum.inr i) * subst (el φ (pl hl φ)) (D (Sum.inr i) S)) =
      coeff (jk (t, t)) (∑ i, u i * subst (el (mi hl φ) φ) (D (Sum.inr i) S)) := by
    rw [← diag_rot hl, map_sum]; congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, rot_back hl φ h0]; congr 1; exact RingEquiv.symm_apply_apply _ _
  rw [second, ← map_add, ← sum_add_distrib]
  have : Eqn (k + k) (∑ i, (el u (pl hl u) (Sum.inl i) * subst (el φ (pl hl φ)) (D (Sum.inl i) S) + u i * subst (el (mi hl φ) φ) (D (Sum.inr i) S))) (∑ _i : ι, 0) := by
    refine Eqn.sum fun i _ => ?_
    have := (o i).mul0 (hE i)
    refine Eq.subst (motive := fun z => Eqn (k + k) z 0) ?_ this
    rw [Err]; simp only [el, Sum.elim_inl]; ring
  rw [this _ (by rw [jk_deg]; omega), sum_const_zero, map_zero]

/-! ### gauge -/
/-- ψ_s = x_s (1 + A_s), A_s invariant under the rotation -/
theorem gauge (F : Ser ι) {φ : ι → Ser (ι ⊕ ι)} (h0 : ∀ i, constantCoeff (φ i) = 0) (A : ι ⊕ ι → Ser (ι ⊕ ι)) (hA : ∀ s, rot hl (A s) = A s)
    (hE : ∀ i, Err hl (SF F) φ i = 0) (i : ι) : Err hl (SF F) (fun j => subst (fun s => X s * (1 + A s)) (φ j)) i = 0 := by
  set ψ : ι ⊕ ι → Ser (ι ⊕ ι) := fun s => X s * (1 + A s)
  have p0 : ∀ s, constantCoeff (ψ s) = 0 := fun s => by simp only [ψ]; rw [map_mul, constantCoeff_X, zero_mul]
  have hp := hasSubst_of_constantCoeff_zero p0
  have rp : ∀ s, rot hl (ψ s) = C (lamv lam s) * ψ s := fun s => by
    simp only [ψ]; rw [map_mul, map_add, map_one, hA, rot_apply, resc_X]; ring
  have com : ∀ G : Ser (ι ⊕ ι), subst ψ (rot hl G) = rot hl (subst ψ G) := fun G => by
    rw [rot_apply, rot_apply, rescale_subst _ hp (hasSubst_of_constantCoeff_zero fun s => by rw [const_rescale, p0])]
    have : (fun s => rescale (lamv lam) (ψ s)) = fun s => C (lamv lam s) * ψ s := funext rp
    rw [this, rescale_eq_subst, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun s => by rw [Pi.smul_apply', smul_eq_C_mul, map_mul, constantCoeff_X, mul_zero]) hp]
    congr 1; funext s; rw [Pi.smul_apply', smul_eq_C_mul, subst_mul hp, subst_C, subst_X hp]
  have com' : ∀ G : Ser (ι ⊕ ι), subst ψ ((rot hl).symm G) = (rot hl).symm (subst ψ G) := fun G => by
    apply (rot hl).injective; rw [← com, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  have key : Err hl (SF F) (fun j => subst ψ (φ j)) i = subst ψ (Err hl (SF F) φ i) := by
    rw [Err, Err, subst_add hp, subst_comp_subst_apply (hs_el (mi0 hl φ h0) h0) hp, subst_comp_subst_apply (hs_el h0 (pl0 hl φ h0)) hp]
    congr 2
    · funext s; rcases s with s | s
      · exact (com' _).symm
      · rfl
    · funext s; rcases s with s | s
      · rfl
      · exact (com _).symm
  rw [key, hE, subst_zero' hp]

variable {f : ι → ℂ} (hf : ∀ i, f i * (lam i + (lam i)⁻¹ + 2) = 2) {g : ℝ} {T : ℕ} (g0 : 0 ≤ g) (hd : Dio lam g T) (hm : ∀ i, lam i ≠ -1)

/-- the part of u_{idx s} divisible by x_s with weight χ(s), divided by x_s -/
noncomputable def gA (u : ι → Ser (ι ⊕ ι)) (k : ℕ) (s : ι ⊕ ι) : Ser (ι ⊕ ι) := fun q => if wt q = 0 ∧ q.degree + 1 = k then coeff (q + Finsupp.single s 1) (u (s.elim id id)) else 0
theorem coeff_gA (u : ι → Ser (ι ⊕ ι)) (k : ℕ) (s : ι ⊕ ι) (q) : coeff q (gA u k s) = if wt q = 0 ∧ q.degree + 1 = k then coeff (q + Finsupp.single s 1) (u (s.elim id id)) else 0 := rfl
theorem wt_single (s : ι ⊕ ι) : wt (Finsupp.single s 1) = chi s := by
  funext i; rcases s with j | j <;> simp [wt_apply, chi, Finsupp.single_apply, Pi.single_apply, eq_comm] <;> split_ifs <;> simp
theorem gA_rot (u : ι → Ser (ι ⊕ ι)) (k s) : rot hl (gA u k s) = gA u k s := by
  ext q; rw [coeff_rot, coeff_gA]; split_ifs with h
  · rw [h.1, pw_zero, one_mul]
  · rw [mul_zero]
/-- x_s A_s is the resonant part of u -/
theorem coeff_XgA (u : ι → Ser (ι ⊕ ι)) (k : ℕ) (s : ι ⊕ ι) (p : ι ⊕ ι →₀ ℕ) (hp : p.degree = k) :
    coeff p (X s * gA u k s) = if wt p = chi s then coeff p (u (s.elim id id)) else 0 := by
  classical
  by_cases hs : p s = 0
  · have z : coeff p (X s * gA u k s) = 0 := by
      rw [X, coeff_monomial_mul, ite_eq_right]
      intro h; have := h s; simp [hs] at this
    rw [z]
    split_ifs with h
    · exfalso
      have := congrFun h (s.elim id id)
      rcases s with i | i <;> simp [wt_apply, chi, hs] at this <;> omega
    · rfl
  · have le : Finsupp.single s 1 ≤ p := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hs)
    obtain ⟨q, rfl⟩ := exists_add_of_le le
    have d : q.degree + 1 = k := by rw [← hp, map_add]; simp [add_comm]
    rw [X, coeff_add_monomial_mul, one_mul, coeff_gA, map_add, wt_single, add_comm q]
    simp only [d, and_true, add_eq_left]

include hf g0 hd in
/-- **One degree of uniqueness**: φ can be replaced by a gauge equivalent solution closer to φ'. -/
theorem gauge_step {F F' : Ser ι} (hF : Bs f F) {φ φ' : ι → Ser (ι ⊕ ι)} (nφ : Nrm φ) (hE : ∀ i, Err hl (SF F) φ i = 0) (hE' : ∀ i, Err hl (SF F') φ' i = 0)
    {k : ℕ} (k2 : 2 ≤ k) (hk : ∀ i, Eqn k (φ' i) (φ i)) (hFF : Eqn (k + 2) F' F) :
    ∃ ψ : ι → Ser (ι ⊕ ι), Nrm ψ ∧ (∀ i, Err hl (SF F) ψ i = 0) ∧ ∀ i, Eqn (k + 1) (φ' i) (ψ i) := by
  have h0 := nφ.h0
  set u : ι → Ser (ι ⊕ ι) := fun i => φ' i - φ i
  have uo : ∀ i, Eqn k (u i) 0 := fun i => eqn_iff.mp (hk i)
  have fu : φ + u = φ' := funext fun i => by simp only [u]; rw [Pi.add_apply, add_sub_cancel]
  have h0' : ∀ i, constantCoeff (φ' i) = 0 := fun i => by rw [((hk i).mono (by omega : 0 + 1 ≤ k)).const, h0]
  -- u_k is resonant
  have ur : ∀ i p, p.degree = k → wt p ≠ chi (Sum.inl i) → wt p ≠ chi (Sum.inr i) → coeff p (u i) = 0 := fun i p hp h1 h2 => by
    have L := err_lead hl hF (by omega : 1 ≤ k) h0 uo i p hp
    rw [fu, hE, map_zero, zero_add] at L
    have S1 := hFF.SF
    have E1 : Eqn (k + 1) (Err hl (SF F) φ' i) (Err hl (SF F') φ' i) :=
      ((S1.D _).symm.subst_right (by rintro (s | s); exacts [mi0 hl φ' h0' s, h0' s])).add ((S1.D _).symm.subst_right (by rintro (s | s); exacts [h0' s, pl0 hl φ' h0' s]))
    rw [E1 p (by omega), hE', map_zero] at L
    refine (mul_eq_zero.mp L.symm).resolve_left (dv_ne hl hf g0 hd i p ?_ ?_)
    · intro h; exact h2 (by rw [h]; simp [chi])
    · intro h; exact h1 (by rw [h]; simp [chi])
  set A := gA u k
  set ω : ι ⊕ ι → Ser (ι ⊕ ι) := fun s => X s * A s
  have ωo : ∀ s, Eqn k (ω s) 0 := fun s => by
    have : Eqn (k - 1) (A s) 0 := fun q hq => by simp only [A]; rw [coeff_gA, ite_eq_right (by omega), map_zero]
    have := Eqn.gain (constantCoeff_X s) this
    rwa [mul_zero, Nat.sub_add_cancel (by omega)] at this
  have x0 : ∀ s : ι ⊕ ι, constantCoeff (X s : Ser (ι ⊕ ι)) = 0 := fun s => constantCoeff_X s
  have eψ : (fun s => X s * (1 + A s)) = X + ω := funext fun s => by simp only [ω]; rw [Pi.add_apply]; ring
  have b0 : ∀ s, constantCoeff ((X + ω : ι ⊕ ι → Ser (ι ⊕ ι)) s) = 0 := fun s => by rw [Pi.add_apply, map_add, x0, ((ωo s).mono (by omega : 0 + 1 ≤ k)).const, map_zero, add_zero]
  have hb := hasSubst_of_constantCoeff_zero b0
  refine ⟨fun j => subst (fun s => X s * (1 + A s)) (φ j), fun j => ?_, gauge hl F h0 A (gA_rot hl u k) hE, fun j => ?_⟩
  · rw [eψ]
    have := (Eqn.subst_left hb HasSubst.X (fun s => by have := (Eqn.refl k (X s : Ser (ι ⊕ ι))).add (ωo s); rwa [add_zero] at this) (φ j)).mono k2
    rw [subst_self] at this
    exact this.trans (nφ j)
  · rw [eψ]
    -- φ_j(X+ω) = φ_j + ω_{z_j} + ω_{w_j} mod degree k+1
    have R := subst_lead (n := k) (by omega) b0 x0 (fun s => by have := (Eqn.refl k (X s : Ser (ι ⊕ ι))).add (ωo s); rwa [add_zero] at this) (eqn_iff.mp (nφ j))
    rw [show k + 2 - 1 = k + 1 by omega, subst_self, subst_sub hb, subst_add hb, subst_X hb, subst_X hb] at R
    have R' := R.add (Eqn.refl (k + 1) ((X + ω : ι ⊕ ι → Ser (ι ⊕ ι)) (Sum.inl j) + (X + ω : ι ⊕ ι → Ser (ι ⊕ ι)) (Sum.inr j)))
    rw [sub_add_cancel] at R'
    refine Eqn.trans ?_ R'.symm
    refine eqn_iff.mpr fun p hp => ?_
    have e : φ' j - (id (φ j - (X (Sum.inl j) + X (Sum.inr j))) + ((X + ω : ι ⊕ ι → Ser (ι ⊕ ι)) (Sum.inl j) + (X + ω : ι ⊕ ι → Ser (ι ⊕ ι)) (Sum.inr j))) = u j - (ω (Sum.inl j) + ω (Sum.inr j)) := by
      simp only [u, Pi.add_apply, id]; ring
    rw [e, map_sub, map_add, map_zero]
    by_cases hp' : p.degree < k
    · rw [uo j p hp', ωo _ p hp', ωo _ p hp', map_zero, add_zero, sub_zero]
    have pk : p.degree = k := by omega
    simp only [ω, A]
    rw [coeff_XgA u k _ p pk, coeff_XgA u k _ p pk]
    simp only [Sum.elim_inl, Sum.elim_inr, id]
    by_cases c1 : wt p = chi (Sum.inl j)
    · have : chi (Sum.inl j) ≠ chi (Sum.inr j) := fun h => by have := congrFun h j; simp [chi] at this
      rw [ite_eq_left c1, ite_eq_right (by rw [c1]; exact this), add_zero, sub_self]
    · by_cases c2 : wt p = chi (Sum.inr j)
      · rw [ite_eq_right c1, ite_eq_left c2, zero_add, sub_self]
      · rw [ite_eq_right c1, ite_eq_right c2, add_zero, sub_zero, ur j p pk c1 c2]

include hm in
/-- agreement of φ to order k gives agreement of F to order k+1 -/
theorem F_step {F F' : Ser ι} (hq : Sqr F) (hq' : Sqr F') {φ φ' : ι → Ser (ι ⊕ ι)} (nφ : Nrm φ) (hE : ∀ i, Err hl (SF F) φ i = 0) (hE' : ∀ i, Err hl (SF F') φ' i = 0)
    {k : ℕ} (k2 : 2 ≤ k) (hk : ∀ i, Eqn k (φ' i) (φ i)) (hFF : Eqn (k + 1) F' F) : Eqn (k + 2) F' F := by
  have h0 := nφ.h0
  have h0' : ∀ i, constantCoeff (φ' i) = 0 := fun i => by rw [((hk i).mono (by omega : 0 + 1 ≤ k)).const, h0]
  set Δ := F' - F
  have Δo : Eqn (k + 1) Δ 0 := eqn_iff.mp hFF
  have Δs : Sqr Δ := fun N hN => by simp only [Δ]; rw [map_sub, hq N hN, hq' N hN, sub_zero]
  refine eqn_iff.mpr fun p hp => ?_
  by_cases hp' : p.degree < k + 1
  · exact Δo p hp'
  rw [map_zero]
  by_cases hN : ∃ s : ι →₀ ℕ, p = s + s
  swap
  · exact Δs p fun s hs => hN ⟨s, hs⟩
  obtain ⟨t, rfl⟩ := hN
  have dt : 2 * t.degree = k + 1 := by rw [map_add] at hp hp'; omega
  have t0 : t ≠ 0 := fun h => by rw [h] at dt; simp at dt
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp t0
  have ha : t a ≠ 0 := by simpa using ha
  -- averages of exact solutions vanish
  have av : ∀ {F : Ser ι} {φ : ι → Ser (ι ⊕ ι)}, (∀ i, constantCoeff (φ i) = 0) → (∀ i, Err hl (SF F) φ i = 0) → coeff (jk (t, t)) (subst (el φ (pl hl φ)) (SF F)) = 0 := fun {F φ} h0 hE => by
    have nn := noether hl (SF F) φ h0 (Sum.inl a) t
    rw [sum_eq_zero fun i _ => by rw [hE, zero_mul], map_zero, jk_diag] at nn
    exact (mul_eq_zero.mp nn.symm).resolve_left (by exact_mod_cast ha)
  set u : ι → Ser (ι ⊕ ι) := fun i => φ' i - φ i
  have fu : φ + u = φ' := funext fun i => by simp only [u]; rw [Pi.add_apply, add_sub_cancel]
  have S1 := hFF.SF
  have E1 : ∀ i, Eqn k (Err hl (SF F') φ i) 0 := fun i => by
    have := ((S1.D (Sum.inr i)).subst_right (a := el (mi hl φ) φ) (by rintro (s | s); exacts [mi0 hl φ h0 s, h0 s])).add
      ((S1.D (Sum.inl i)).subst_right (a := el φ (pl hl φ)) (by rintro (s | s); exacts [h0 s, pl0 hl φ h0 s]))
    exact this.trans (by change Eqn k (Err hl (SF F) φ i) 0; rw [hE]; exact Eqn.refl _ _)
  have V := avg_var hl h0 (by omega : 1 ≤ k) (fun i => eqn_iff.mp (hk i)) E1 t (by omega)
  change coeff _ (subst (el (φ + u) (pl hl (φ + u))) (SF F')) = _ at V
  rw [fu, av h0' hE'] at V
  have M := avg_lead hl nφ Δs Δo t dt
  simp only [Δ] at M
  rw [SF_sub, subst_sub (hs_el h0 (pl0 hl φ h0)), map_sub, ← V, av h0 hE, sub_zero] at M
  exact (mul_eq_zero.mp M.symm).resolve_left (Mt_ne hl hm t)

omit [DecidableEq ι] in
theorem dbl_two {s : ι →₀ ℕ} (h : (s + s).degree < 3) (s0 : s ≠ 0) : ∃ i, s = Finsupp.single i 1 := by
  classical
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp s0
  have hi : s i ≠ 0 := by simpa using hi
  have le : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  obtain ⟨q, rfl⟩ := exists_add_of_le le
  have : q.degree = 0 := by rw [map_add, map_add, Finsupp.degree_single] at h; omega
  exact ⟨i, by rw [(Finsupp.degree_eq_zero_iff _).mp this, add_zero]⟩
theorem sqr_bs {F : Ser ι} (hq : Sqr F) (c : constantCoeff F = 1) : Bs (fun i => coeff (Finsupp.single i 1 + Finsupp.single i 1) F) F := by
  have B := F00_sqr (ι := ι) fun i => coeff (Finsupp.single i 1 + Finsupp.single i 1) F
  intro p hp
  change _ = coeff p (F00 _)
  by_cases hN : ∃ s : ι →₀ ℕ, p = s + s
  swap
  · rw [hq p fun s hs => hN ⟨s, hs⟩, B p fun s hs => hN ⟨s, hs⟩]
  obtain ⟨s, rfl⟩ := hN
  by_cases s0 : s = 0
  · subst s0; rw [add_zero, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, c, F00, map_add, map_one, map_sum]; simp
  obtain ⟨i, rfl⟩ := dbl_two hp s0
  have ne : (Finsupp.single i 1 + Finsupp.single i 1 : ι →₀ ℕ) ≠ 0 := fun h => by have := DFunLike.congr_fun h i; simp at this
  rw [F00, map_add, coeff_one, ite_eq_right ne, zero_add, map_sum, sum_eq_single i]
  · rw [coeff_C_mul, X_pow_eq, coeff_monomial, ← Finsupp.single_add, ite_eq_left rfl, mul_one]
  · intro j _ hj
    rw [coeff_C_mul, X_pow_eq, coeff_monomial, ← Finsupp.single_add, ite_eq_right, mul_zero]
    intro h; have := DFunLike.congr_fun h i; simp [Finsupp.single_apply, hj] at this
  · exact fun h => absurd (mem_univ _) h

include hf in
/-- the quadratic part of F is determined by λ -/
theorem sol_bs {F : Ser ι} (hq : Sqr F) (c : constantCoeff F = 1) {φ : ι → Ser (ι ⊕ ι)} (nφ : Nrm φ) (hE : ∀ i, Err hl (SF F) φ i = 0) : Bs f F := by
  have B := sqr_bs hq c
  have : (fun i => coeff (Finsupp.single i 1 + Finsupp.single i 1) F) = f := funext fun i => by
    set d := fun i => coeff (Finsupp.single i 1 + Finsupp.single i 1) F
    have z : ∀ i : ι, constantCoeff ((0 : ι → Ser (ι ⊕ ι)) i) = 0 := fun _ => map_zero _
    have L := err_lead hl B (n := 1) le_rfl (φ := 0) (u := φ) z (fun i => eqn_one (by rw [nφ.h0, map_zero])) i (Finsupp.single (Sum.inl i) 1) (by simp)
    have E0 : coeff (Finsupp.single (Sum.inl i) 1) (Err hl (SF F) (0 : ι → Ser (ι ⊕ ι)) i) = 0 := by
      have c1 : el (mi hl (0 : ι → Ser (ι ⊕ ι))) 0 = fun _ => 0 := funext fun s => by rcases s with s | s; exacts [map_zero _, rfl]
      have c2 : el 0 (pl hl (0 : ι → Ser (ι ⊕ ι))) = fun _ => 0 := funext fun s => by rcases s with s | s; exacts [rfl, map_zero _]
      have k : ∀ G : Ser (ι ⊕ ι), coeff (Finsupp.single (Sum.inl i) 1) (subst (fun _ : ι ⊕ ι => (0 : Ser (ι ⊕ ι))) G) = 0 := fun G => by
        have e : subst (fun _ : ι ⊕ ι => (0 : Ser (ι ⊕ ι))) G = C (constantCoeff G) := subst_zero_eq_C_constantCoeff
        rw [e, coeff_C, ite_eq_right]; intro h; have := DFunLike.congr_fun h (Sum.inl i); simp at this
      rw [Err, c1, c2, map_add, k, k, add_zero]
    have E1 : coeff (Finsupp.single (Sum.inl i) 1) (φ i) = 1 := by
      rw [nφ i _ (by simp), map_add, coeff_X, coeff_X, ite_eq_left rfl, ite_eq_right, add_zero]
      intro h; have := DFunLike.congr_fun h (Sum.inl i); simp at this
    rw [zero_add, hE, map_zero, E0, zero_add, E1, mul_one, dv, wt_single, pw_chi hl] at L
    simp only [lamv, Sum.elim_inl] at L
    have h := hf i
    have ne : lam i + (lam i)⁻¹ + 2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; norm_num at h
    exact mul_right_cancel₀ ne (by linear_combination -L - h)
  rwa [this] at B

include hf g0 hd hm in
/-- **Uniqueness of F.** -/
theorem F_unique {F F' : Ser ι} (hq : Sqr F) (hq' : Sqr F') (c : constantCoeff F = 1) (c' : constantCoeff F' = 1) {φ φ' : ι → Ser (ι ⊕ ι)} (nφ : Nrm φ) (nφ' : Nrm φ')
    (hE : ∀ i, Err hl (SF F) φ i = 0) (hE' : ∀ i, Err hl (SF F') φ' i = 0) : F' = F := by
  have B := sol_bs hl hf hq c nφ hE
  have B' := sol_bs hl hf hq' c' nφ' hE'
  have main : ∀ k, 2 ≤ k → Eqn (k + 1) F' F ∧ ∃ ψ : ι → Ser (ι ⊕ ι), Nrm ψ ∧ (∀ i, Err hl (SF F) ψ i = 0) ∧ ∀ i, Eqn k (φ' i) (ψ i) := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨B'.trans B.symm, φ, nφ, hE, fun i => (nφ' i).trans (nφ i).symm⟩
    | succ k hk ih =>
      obtain ⟨e, ψ, nψ, Eψ, h⟩ := ih
      have e2 := F_step hl hm hq hq' nψ Eψ hE' hk h e
      obtain ⟨ψ', a, b, c⟩ := gauge_step hl hf g0 hd B nψ Eψ hE' hk h e2
      exact ⟨e2, ψ', a, b, c⟩
  exact eq_of_Eqn fun n => ((main (n + 2) (by omega)).1).mono (by omega)
end

/-! ### reality -/
/-- complex conjugation of the coefficients -/
noncomputable def cj {β : Type*} : Ser β →+* Ser β := MvPowerSeries.map (starRingEnd ℂ)
theorem coeff_cj {β : Type*} (F : Ser β) (p) : coeff p (cj F) = starRingEnd ℂ (coeff p F) := coeff_map _ _ _
theorem const_cj {β : Type*} (F : Ser β) : constantCoeff (cj F) = starRingEnd ℂ (constantCoeff F) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_cj, coeff_zero_eq_constantCoeff_apply]
theorem cj_X {β : Type*} (i : β) : cj (X i : Ser β) = X i := map_X _ _
theorem cj_subst {β κ : Type*} {a : κ → Ser β} (ha : HasSubst a) (F : Ser κ) : cj (subst a F) = subst (fun i => cj (a i)) (cj F) := map_subst ha F
theorem cj_D {β : Type*} (i : β) (F : Ser β) : cj (D i F) = D i (cj F) := by
  ext N; rw [coeff_cj, coeff_D, coeff_D, coeff_cj, map_mul, map_add, map_one, map_natCast]
theorem cj_gs : cj (gs : Ser ι) = gs := by
  have h : (cj (gs : Ser ι)) ^ 2 = 1 - ∑ i, X i ^ 2 := by rw [← map_pow, gs_sq, map_sub, map_one, map_sum]; simp only [map_pow, cj_X]
  have c : constantCoeff (cj (gs : Ser ι) + gs) ≠ 0 := by rw [map_add, const_cj, gs_zero, map_one]; norm_num
  have e : (cj (gs : Ser ι) + gs) * (cj gs - gs) = 0 := by linear_combination h - gs_sq (ι := ι)
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left fun h0 => c (by rw [h0, map_zero]))
theorem cj_GG {β : Type*} {y y' : ι → Ser β} (h : ∀ i, constantCoeff (y i) = 0) (h' : ∀ i, constantCoeff (y' i) = 0) : cj (GG y y') = GG (fun i => cj (y i)) fun i => cj (y' i) := by
  rw [GG, GG, map_add, cj_subst (hasSubst_of_constantCoeff_zero h), cj_subst (hasSubst_of_constantCoeff_zero h'), cj_gs]
theorem cj_mm {β : Type*} {y y' : ι → Ser β} (h : ∀ i, constantCoeff (y i) = 0) (h' : ∀ i, constantCoeff (y' i) = 0) (l) : cj (mm y y' l) = mm (fun i => cj (y i)) (fun i => cj (y' i)) l := by
  have c1 : constantCoeff (GG y y') ≠ 0 := by rw [GG_zero h h']; norm_num
  have hc : ∀ {z : ι → Ser β}, (∀ i, constantCoeff (z i) = 0) → ∀ i, constantCoeff (cj (z i)) = 0 := fun h i => by rw [const_cj, h, map_zero]
  have c2 : constantCoeff (GG (fun i => cj (y i)) fun i => cj (y' i)) ≠ 0 := by rw [GG_zero (hc h) (hc h')]; norm_num
  have t : cj (GG y y')⁻¹ * (GG (fun i => cj (y i)) fun i => cj (y' i)) = 1 := by
    rw [← cj_GG h h', ← map_mul, MvPowerSeries.inv_mul_cancel _ c1, map_one]
  have e : cj (GG y y')⁻¹ = (GG (fun i => cj (y i)) fun i => cj (y' i))⁻¹ := (MvPowerSeries.eq_inv_iff_mul_eq_one c2).mpr t
  rw [mm, mm, map_mul, map_add, e]
theorem cj_SF (F : Ser ι) : cj (SF F) = SF (cj F) := by
  have a := hasSubst_of_constantCoeff_zero (mm_zero (X0 (ι := ι) Sum.inl) (X0 (ι := ι) (β := ι ⊕ ι) Sum.inr))
  rw [SF, SF, map_mul, cj_GG (X0 _) (X0 _), cj_subst a]
  simp only [cj_mm (X0 (ι := ι) Sum.inl) (X0 (ι := ι) (β := ι ⊕ ι) Sum.inr), cj_X]

variable {lam : ι → ℂ} (hn : ∀ i, ‖lam i‖ = 1) (hl : ∀ i, lam i ≠ 0)
include hn in
omit [Fintype ι] [DecidableEq ι] in
theorem cj_rot (F : Ser (ι ⊕ ι)) : cj (rot hl F) = (rot hl).symm (cj F) := by
  have h : ∀ i, starRingEnd ℂ (lam i) = (lam i)⁻¹ := fun i => by rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]; simp
  ext p
  rw [rot_apply, rot_symm, coeff_cj, coeff_rescale, coeff_rescale, coeff_cj, map_mul, Finsupp.prod, Finsupp.prod, map_prod]; congr 1
  refine prod_congr rfl fun s _ => ?_
  rw [map_pow]; congr 1
  rcases s with i | i
  · simp only [lamv, Sum.elim_inl, Pi.inv_apply, h]
  · simp only [lamv, Sum.elim_inr, Pi.inv_apply, map_inv₀, h]
include hn in
omit [Fintype ι] [DecidableEq ι] in
theorem cj_rot_symm (F : Ser (ι ⊕ ι)) : cj ((rot hl).symm F) = rot hl (cj F) := by
  have := cj_rot hn hl ((rot hl).symm F)
  rw [RingEquiv.apply_symm_apply] at this; rw [this, RingEquiv.apply_symm_apply]

include hn in
/-- the conjugate series, with z and w exchanged, solve the same equation -/
theorem cj_sol {F : Ser ι} {φ : ι → Ser (ι ⊕ ι)} (h0 : ∀ i, constantCoeff (φ i) = 0) (hE : ∀ i, Err hl (SF F) φ i = 0) (i : ι) :
    Err hl (SF (cj F)) (fun j => sw (cj (φ j))) i = 0 := by
  have c0 : ∀ i, constantCoeff (cj (φ i)) = 0 := fun i => by rw [const_cj, h0, map_zero]
  have hA : HasSubst fun s => cj (el (mi hl φ) φ s) := hasSubst_of_constantCoeff_zero (by rintro (s | s); exacts [by rw [const_cj]; exact (congrArg _ (mi0 hl φ h0 s)).trans (map_zero _), c0 s])
  have hB : HasSubst fun s => cj (el φ (pl hl φ) s) := hasSubst_of_constantCoeff_zero (by rintro (s | s); exacts [c0 s, by rw [const_cj]; exact (congrArg _ (pl0 hl φ h0 s)).trans (map_zero _)])
  have key : sw (cj (Err hl (SF F) φ i)) = Err hl (SF (cj F)) (fun j => sw (cj (φ j))) i := by
    rw [Err, Err, map_add, cj_subst (hs_el (mi0 hl φ h0) h0), cj_subst (hs_el h0 (pl0 hl φ h0)), cj_D, cj_D, cj_SF, map_add, sw_subst hA, sw_subst hB]
    congr 2
    · funext s; rcases s with s | s
      · change sw (cj ((rot hl).symm (φ s))) = (rot hl).symm (sw (cj (φ s)))
        rw [cj_rot_symm hn hl, sw_rot]
      · rfl
    · funext s; rcases s with s | s
      · rfl
      · change sw (cj (rot hl (φ s))) = rot hl (sw (cj (φ s)))
        rw [cj_rot hn hl, sw_rot_symm]
  rw [← key, hE, map_zero, map_zero]

include hn in
/-- **F is real.** -/
theorem F_real {f : ι → ℂ} (hf : ∀ i, f i * (lam i + (lam i)⁻¹ + 2) = 2) {g : ℝ} {T : ℕ} (g0 : 0 ≤ g) (hd : Dio lam g T) (hm : ∀ i, lam i ≠ -1)
    {F : Ser ι} (hq : Sqr F) (c : constantCoeff F = 1) {φ : ι → Ser (ι ⊕ ι)} (nφ : Nrm φ) (hE : ∀ i, Err hl (SF F) φ i = 0) (N) : (coeff N F).im = 0 := by
  have n' : Nrm fun j => sw (cj (φ j)) := fun i p hp => by
    have e : ∀ q : ι ⊕ ι →₀ ℕ, starRingEnd ℂ (coeff q (X (Sum.inl i) + X (Sum.inr i) : Ser (ι ⊕ ι))) = coeff q (X (Sum.inl i) + X (Sum.inr i)) := fun q => by
      rw [← coeff_cj, map_add, cj_X, cj_X]
    rw [coeff_sw, coeff_cj, nφ i _ (by rw [swe_deg]; exact hp), e, ← coeff_sw]
    exact congrArg (coeff p) (phi0_sm.sw i)
  have := F_unique hl hf g0 hd hm hq (F' := cj F) (fun N hN => by rw [coeff_cj, hq N hN, map_zero]) c (by rw [const_cj, c, map_one]) nφ n' hE (cj_sol hn hl nφ.h0 hE)
  have := congrArg (coeff N) this
  rw [coeff_cj] at this
  exact Complex.conj_eq_iff_im.mp this
end Treschev.N
#print axioms Treschev.N.F_real
#print axioms Treschev.N.F_unique
#print axioms Treschev.N.cj_sol
