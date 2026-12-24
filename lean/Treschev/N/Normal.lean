import Treschev.N.Legendre
/-! # The normalized gauge: a canonical convergent conjugacy, its uniqueness, reality and parity -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {lam : ι → ℂ} (hl : ∀ i, lam i ≠ 0)

include hl in
theorem prod_lamv (K : ι ⊕ ι →₀ ℕ) : ∏ s, lamv lam s ^ K s = pw lam (wt K) := by
  have h := coeff_rot hl (monomial K 1) K
  rw [rot_apply, coeff_rescale, coeff_monomial_same, mul_one, mul_one, Finsupp.prod_fintype _ _ fun _ => pow_zero _] at h
  exact h

section gauge
variable {ψ : ι ⊕ ι → Ser (ι ⊕ ι)} (p0 : ∀ s, constantCoeff (ψ s) = 0) (rp : ∀ s, rot hl (ψ s) = C (lamv lam s) * ψ s)
include p0 rp
/-- a substitution that multiplies like the variables commutes with the rotation -/
theorem com_rot (G : Ser (ι ⊕ ι)) : subst ψ (rot hl G) = rot hl (subst ψ G) := by
  have hp := hasSubst_of_constantCoeff_zero p0
  rw [rot_apply, rot_apply, rescale_subst _ hp (hasSubst_of_constantCoeff_zero fun s => by rw [const_rescale, p0])]
  have : (fun s => rescale (lamv lam) (ψ s)) = fun s => C (lamv lam s) * ψ s := funext rp
  rw [this, rescale_eq_subst, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun s => by rw [Pi.smul_apply', smul_eq_C_mul, map_mul, constantCoeff_X, mul_zero]) hp]
  congr 1; funext s; rw [Pi.smul_apply', smul_eq_C_mul, subst_mul hp, subst_C, subst_X hp]
theorem com_rot_symm (G : Ser (ι ⊕ ι)) : subst ψ ((rot hl).symm G) = (rot hl).symm (subst ψ G) := by
  apply (rot hl).injective; rw [← com_rot hl p0 rp, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
/-- the error is covariant under gauge transformations -/
theorem gauge_err (S : Ser (ι ⊕ ι)) {φ : ι → Ser (ι ⊕ ι)} (h0 : ∀ i, constantCoeff (φ i) = 0) (i : ι) :
    Err hl S (fun j => subst ψ (φ j)) i = subst ψ (Err hl S φ i) := by
  have hp := hasSubst_of_constantCoeff_zero p0
  rw [Err, Err, subst_add hp, subst_comp_subst_apply (hs_el (mi0 hl φ h0) h0) hp, subst_comp_subst_apply (hs_el h0 (pl0 hl φ h0)) hp]
  congr 2
  · funext s; rcases s with s | s
    · exact (com_rot_symm hl p0 rp _).symm
    · rfl
  · funext s; rcases s with s | s
    · rfl
    · exact (com_rot hl p0 rp _).symm

variable {g : ℝ} {T : ℕ} (g0 : 0 ≤ g) (hd : Dio lam g T)
include g0 hd
/-- gauge transformations preserve the weights -/
theorem subst_wt (F : Ser (ι ⊕ ι)) (p) (h : coeff p (subst ψ F) ≠ 0) : ∃ K, coeff K F ≠ 0 ∧ wt K = wt p := by
  have hp := hasSubst_of_constantCoeff_zero p0
  obtain ⟨A, hA⟩ := (Loc.sb hp).coeff_eq p
  rw [← sb_apply hp, hA] at h
  obtain ⟨K, -, hK⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨K, left_ne_zero_of_mul hK, ?_⟩
  have h1 := right_ne_zero_of_mul hK
  rw [sb_mono] at h1
  have r : rot hl (∏ s, ψ s ^ K s) = C (pw lam (wt K)) * ∏ s, ψ s ^ K s := by
    rw [map_prod, ← prod_lamv hl, map_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun s _ => by rw [map_pow, rp, mul_pow, map_pow]
  have := congrArg (coeff p) r
  rw [coeff_rot, coeff_C_mul] at this
  have e := mul_right_cancel₀ h1 this
  by_contra hne
  refine dio_ne g0 hd (s := wt p - wt K) (fun h => hne (sub_eq_zero.mp h).symm) ?_
  rw [sub_eq_add_neg, pw_add hl, pw_neg hl, e, mul_inv_cancel₀ (pw_ne hl _)]
end gauge

/-- no resonant terms except z + w -/
def Rn (φ : ι → Ser (ι ⊕ ι)) : Prop := ∀ i p, 2 ≤ p.degree → (wt p = chi (Sum.inl i) ∨ wt p = chi (Sum.inr i)) → coeff p (φ i) = 0

theorem chi_ne (i : ι) : chi (Sum.inl i) ≠ chi (Sum.inr i) := fun h => by have := congrFun h i; simp [chi] at this

section
variable {f : ι → ℂ} (hf : ∀ i, f i * (lam i + (lam i)⁻¹ + 2) = 2) {g : ℝ} {T : ℕ} (g0 : 0 ≤ g) (hd : Dio lam g T)
include g0 hd

/-- **A convergent gauge without resonant terms.** -/
theorem exists_normal {F : Ser ι} {φ : ι → Ser (ι ⊕ ι)} (nφ : Nrm φ) (cφ : ∀ i, Cv (φ i)) (hE : ∀ i, Err hl (SF F) φ i = 0)
    (od : ∀ i p, Even p.degree → coeff p (φ i) = 0) :
    ∃ ψ : ι → Ser (ι ⊕ ι), Nrm ψ ∧ (∀ i, Cv (ψ i)) ∧ (∀ i, Err hl (SF F) ψ i = 0) ∧ Rn ψ ∧ ∀ i p, Even p.degree → coeff p (ψ i) = 0 := by
  set t : ι ⊕ ι → Ser (ι ⊕ ι) := fun s => pr wt (chi s) (φ (s.elim id id))
  have ct : ∀ s p, coeff p (t s) = if wt p = chi s then coeff p (φ (s.elim id id)) else 0 := fun s p => coeff_pr _ _ _ _
  have wX : ∀ (s : ι ⊕ ι) (p : ι ⊕ ι →₀ ℕ), coeff p (X s : Ser (ι ⊕ ι)) ≠ 0 → wt p = chi s := fun s p h => by
    rw [coeff_X] at h
    have : p = Finsupp.single s 1 := by by_contra hc; exact h (ite_eq_right hc)
    rw [this, wt_single]
  have lt : ∀ s, Eqn 2 (t s) (C ((fun _ => 1 : ι ⊕ ι → ℂ) s) * X s) := fun s p hp => by
    rw [map_one, one_mul, ct]
    split_ifs with h
    · rw [nφ _ p hp, map_add]
      rcases s with i | i
      · have : coeff p (X (Sum.inr i) : Ser (ι ⊕ ι)) = 0 := by
          by_contra hc; exact chi_ne i (h.symm.trans (wX _ p hc))
        simp only [Sum.elim_inl, id]; rw [this, add_zero]
      · have : coeff p (X (Sum.inl i) : Ser (ι ⊕ ι)) = 0 := by
          by_contra hc; exact chi_ne i ((wX _ p hc).symm.trans h)
        simp only [Sum.elim_inr, id]; rw [this, zero_add]
    · by_contra hc; exact h (wX s p (Ne.symm hc))
  have cvt : ∀ s, Cv (t s) := fun s => by
    obtain ⟨r, r0, hr⟩ := cφ (s.elim id id)
    exact ⟨r, r0, ne_top_of_le_ne_top hr (nc_pr _ _)⟩
  obtain ⟨b, b0, h1, h2, cb⟩ := exists_inverse t (fun _ => 1) (fun _ => one_ne_zero) lt
  have hb := hasSubst_of_constantCoeff_zero b0
  have t0 : ∀ s, constantCoeff (t s) = 0 := fun s => by rw [(lt s).const (n := 1), map_mul, constantCoeff_X, mul_zero]
  have rt : ∀ s, (rot hl).symm (t s) = C (lamv lam s)⁻¹ * t s := fun s => by
    ext p; rw [coeff_rot_symm, coeff_C_mul, ct]
    split_ifs with h
    · rw [h, pw_chi hl]
    · rw [mul_zero, mul_zero]
  have cc : ∀ s, (C (lamv lam s) : Ser (ι ⊕ ι)) * C (lamv lam s)⁻¹ = 1 := fun s => by rw [← map_mul, mul_inv_cancel₀ (lamv_ne hl s), map_one]
  -- b multiplies like the variables
  have rb : ∀ s, rot hl (b s) = C (lamv lam s) * b s := by
    have c0 : ∀ s, constantCoeff (C (lamv lam s)⁻¹ * rot hl (b s)) = 0 := fun s => by rw [map_mul, rot_apply, const_rescale, b0, mul_zero]
    have r0 : HasSubst fun s => rescale (lamv lam) (b s) := hasSubst_of_constantCoeff_zero fun s => by rw [const_rescale, b0]
    have key : ∀ U : Ser (ι ⊕ ι), subst (fun s => C (lamv lam s)⁻¹ * rot hl (b s)) U = rot hl (subst b ((rot hl).symm U)) := fun U => by
      have hX : HasSubst ((lamv lam)⁻¹ • (X : ι ⊕ ι → Ser (ι ⊕ ι))) := HasSubst.smul_X _
      rw [rot_apply, rescale_subst _ hb r0, rot_symm, rescale_eq_subst (lamv lam)⁻¹, subst_comp_subst_apply hX r0]
      congr 1; funext s; rw [Pi.smul_apply', smul_eq_C_mul, subst_mul r0, subst_C, subst_X r0]; rfl
    have e := inverse_unique t0 c0 h2 fun s => by
      rw [key, rt, subst_mul hb, subst_C, h1, map_mul, rot_apply, rot_apply, resc_C, resc_X, ← mul_assoc, mul_comm (C _) (C (lamv lam s)), cc, one_mul]
    intro s
    have : C (lamv lam s)⁻¹ * rot hl (b s) = b s := congrFun e s
    linear_combination C (lamv lam s) * this - rot hl (b s) * cc s
  have split : ∀ i, subst b (φ i) = X (Sum.inl i) + X (Sum.inr i) + subst b (φ i - t (Sum.inl i) - t (Sum.inr i)) := fun i => by
    rw [subst_sub hb, subst_sub hb, h1, h1]; ring
  have rn : Rn fun i => subst b (φ i) := fun i p hp hw => by
    change coeff p (subst b (φ i)) = 0
    rw [split, map_add, map_add, coeff_X, coeff_X, ite_eq_right, ite_eq_right, zero_add, zero_add]
    · by_contra hc
      obtain ⟨K, hK, wK⟩ := subst_wt hl b0 rb g0 hd _ p hc
      refine hK ?_
      rw [map_sub, map_sub, ct, ct]
      rcases hw with hw | hw
      · rw [ite_eq_left (wK.trans hw), ite_eq_right (by rw [wK, hw]; exact chi_ne i)]; simp
      · rw [ite_eq_left (wK.trans hw), ite_eq_right (by rw [wK, hw]; exact (chi_ne i).symm)]; simp
    · intro h; rw [h] at hp; simp at hp
    · intro h; rw [h] at hp; simp at hp
  have lb : ∀ s, Eqn 2 (b s) (X s) := fun s => by
    have := (lt s).subst_right b0
    rw [h1, map_one, one_mul, subst_X hb] at this; exact this.symm
  refine ⟨fun i => subst b (φ i), fun i => ?_, fun i => (cφ i).subst (cb cvt) b0, fun i => ?_, rn, fun i p hp => ?_⟩
  · have := (nφ i).subst_right b0
    rw [subst_add hb, subst_X hb, subst_X hb] at this
    exact this.trans ((lb _).add (lb _))
  · rw [gauge_err hl b0 rb _ nφ.h0, hE, subst_zero' hb]
  · by_contra hc
    obtain ⟨K, hK, wK⟩ := subst_wt hl b0 rb g0 hd _ p hc
    refine hK (od i K ?_)
    -- the parity of the degree is determined by the weight
    have par : ∀ p : ι ⊕ ι →₀ ℕ, (p.degree : ℤ) = ∑ i, wt p i + 2 * ∑ i, (p (Sum.inr i) : ℤ) := fun p => by
      rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]; simp only [wt_apply, sum_sub_distrib]; push_cast; ring
    have a := par p
    have b := par K
    rw [wK] at b
    obtain ⟨m, hm⟩ := hp
    exact (Int.even_coe_nat _).mp ⟨m + ∑ i, (K (Sum.inr i) : ℤ) - ∑ i, (p (Sum.inr i) : ℤ), by rw [hm] at a; push_cast at a; linarith⟩

include hf in
/-- **Uniqueness of the normalized conjugacy.** -/
theorem normal_unique {F : Ser ι} (hF : Bs f F) {φ φ' : ι → Ser (ι ⊕ ι)} (nφ : Nrm φ) (nφ' : Nrm φ') (hE : ∀ i, Err hl (SF F) φ i = 0)
    (hE' : ∀ i, Err hl (SF F) φ' i = 0) (r : Rn φ) (r' : Rn φ') : φ' = φ := by
  have main : ∀ k, 2 ≤ k → ∀ i, Eqn k (φ' i) (φ i) := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact fun i => (nφ' i).trans (nφ i).symm
    | succ k hk ih =>
      intro i p hp
      by_cases hp' : p.degree < k
      · exact ih i p hp'
      have pk : p.degree = k := by omega
      by_cases c1 : wt p = chi (Sum.inl i)
      · rw [r i p (by omega) (Or.inl c1), r' i p (by omega) (Or.inl c1)]
      by_cases c2 : wt p = chi (Sum.inr i)
      · rw [r i p (by omega) (Or.inr c2), r' i p (by omega) (Or.inr c2)]
      have L := err_lead hl hF (by omega : 1 ≤ k) nφ.h0 (u := fun i => φ' i - φ i) (fun i => eqn_iff.mp (ih i)) i p pk
      have fu : (φ + fun i => φ' i - φ i) = φ' := funext fun i => by rw [Pi.add_apply, add_sub_cancel]
      rw [fu, hE, hE', map_zero, zero_add] at L
      have := (mul_eq_zero.mp L.symm).resolve_left (dv_ne hl hf g0 hd i p (fun h => c2 (by rw [h]; simp [chi])) fun h => c1 (by rw [h]; simp [chi]))
      rw [map_sub] at this; exact sub_eq_zero.mp this
  exact funext fun i => eq_of_Eqn fun n => (main (n + 2) (by omega) i).mono (by omega)

include hf in
/-- **The normalized conjugacy is real.** -/
theorem normal_real (hn : ∀ i, ‖lam i‖ = 1) {F : Ser ι} (hF : Bs f F) (cF : cj F = F) {φ : ι → Ser (ι ⊕ ι)} (nφ : Nrm φ) (hE : ∀ i, Err hl (SF F) φ i = 0)
    (r : Rn φ) (i) : sw (cj (φ i)) = φ i := by
  have n' : Nrm fun j => sw (cj (φ j)) := fun i p hp => by
    have e : ∀ q : ι ⊕ ι →₀ ℕ, starRingEnd ℂ (coeff q (X (Sum.inl i) + X (Sum.inr i) : Ser (ι ⊕ ι))) = coeff q (X (Sum.inl i) + X (Sum.inr i)) := fun q => by
      rw [← coeff_cj, map_add, cj_X, cj_X]
    rw [coeff_sw, coeff_cj, nφ i _ (by rw [swe_deg]; exact hp), e, ← coeff_sw]
    exact congrArg (coeff p) (phi0_sm.sw i)
  have s := cj_sol hn hl nφ.h0 hE
  rw [cF] at s
  refine congrFun (normal_unique hl hf g0 hd hF nφ n' hE s r fun i p hp hw => ?_) i
  rw [coeff_sw, coeff_cj, r i _ (by rw [swe_deg]; exact hp), map_zero]
  rw [wt_swe]
  rcases hw with hw | hw
  · right; rw [hw]; simp [chi]
  · left; rw [hw]; simp [chi]
end
end Treschev.N
#print axioms Treschev.N.exists_normal
#print axioms Treschev.N.normal_real
