import Treschev.N.Lead
/-! # n dimensions: the formal step — approximate solutions of any order -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem wt_swe (p : ι ⊕ ι →₀ ℕ) : wt (swe p) = -wt p := by
  funext i; simp only [wt_apply, swe_apply, Pi.neg_apply, Sum.swap_inl, Sum.swap_inr]; ring
theorem swe_deg (p : ι ⊕ ι →₀ ℕ) : (swe p).degree = p.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
  exact Fintype.sum_equiv (Equiv.sumComm ι ι) _ _ fun s => rfl

section
variable {lam f : ι → ℂ} (hl : ∀ i, lam i ≠ 0) (hf : ∀ i, f i * (lam i + (lam i)⁻¹ + 2) = 2) {g : ℝ} {T : ℕ} (g0 : 0 ≤ g) (hd : Dio lam g T)
include hl hf
theorem dv_eq (i : ι) (p : ι ⊕ ι →₀ ℕ) : dv lam f i p = f i * ((pw lam (wt p) - lam i) * (1 - (pw lam (wt p) * lam i)⁻¹)) := by
  have h1 := pw_ne hl (wt p)
  have h2 := hl i
  have : (pw lam (wt p) - lam i) * (1 - (pw lam (wt p) * lam i)⁻¹) = pw lam (wt p) + (pw lam (wt p))⁻¹ - (lam i + (lam i)⁻¹) := by field_simp; ring
  rw [this, dv]; linear_combination hf i
include g0 hd
/-- the symbol vanishes only at the resonances wt p = ±e_i -/
theorem dv_ne (i : ι) (p : ι ⊕ ι →₀ ℕ) (h1 : wt p ≠ -chi (Sum.inl i)) (h2 : wt p ≠ -chi (Sum.inr i)) : dv lam f i p ≠ 0 := by
  rw [dv_eq hl hf]
  have f0 : f i ≠ 0 := fun h => by have := hf i; rw [h, zero_mul] at this; norm_num at this
  have e1 := pw_chi hl (Sum.inl i)
  have p0 := pw_ne hl (wt p)
  simp only [lamv, Sum.elim_inl] at e1
  refine mul_ne_zero f0 (mul_ne_zero ?_ ?_)
  · intro h
    refine dio_ne g0 hd (s := wt p - chi (Sum.inl i)) (fun e => h2 ?_) ?_
    · rw [sub_eq_zero.mp e]; simp [chi]
    · rw [sub_eq_add_neg, pw_add hl, pw_neg hl, e1, sub_eq_zero.mp h, mul_inv_cancel₀ (hl i)]
  · intro h
    refine dio_ne g0 hd (s := wt p + chi (Sum.inl i)) (fun e => h1 (eq_neg_of_add_eq_zero_left e)) ?_
    rw [pw_add hl, e1]; exact (inv_eq_one.mp (sub_eq_zero.mp h).symm)
end

/-- degree < n part -/
noncomputable def tr' {β : Type*} (n : ℕ) (F : Ser β) : Ser β := fun p => if p.degree < n then coeff p F else 0
theorem coeff_tr' {β : Type*} (n : ℕ) (F : Ser β) (p) : coeff p (tr' n F) = if p.degree < n then coeff p F else 0 := rfl
theorem tr'_eqn {β : Type*} (n : ℕ) (F : Ser β) : Eqn n (tr' n F) F := fun p hp => by rw [coeff_tr', ite_eq_left hp]
theorem tr'_sqr {F : Ser ι} (h : Sqr F) (n) : Sqr (tr' n F) := fun N hN => by rw [coeff_tr', h N hN, ite_self]

/-- symmetry in coefficients -/
theorem sm_iff {u : ι → Ser (ι ⊕ ι)} : Sm u ↔ (∀ i p, coeff (swe p) (u i) = coeff p (u i)) ∧ ∀ ε i p, (p.prod fun s k => ev ε s ^ k) * coeff p (u i) = ev ε (Sum.inl i) * coeff p (u i) := by
  constructor
  · intro h
    exact ⟨fun i p => by rw [← coeff_sw, h.sw], fun ε i p => by rw [← coeff_rescale]; have := congrArg (coeff p) (h.sg ε i); rwa [coeff_C_mul] at this⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => by ext p; rw [coeff_sw, h1], fun ε i => by ext p; rw [sg, coeff_rescale, coeff_C_mul, h2]⟩
theorem tr'_sm {u : ι → Ser (ι ⊕ ι)} (h : Sm u) (n) : Sm fun i => tr' n (u i) := by
  obtain ⟨h1, h2⟩ := sm_iff.mp h
  refine sm_iff.mpr ⟨fun i p => ?_, fun ε i p => ?_⟩
  · rw [coeff_tr', coeff_tr', swe_deg, h1]
  · rw [coeff_tr']; split_ifs
    · exact h2 ε i p
    · rw [mul_zero, mul_zero]

/-- an approximate solution with error of order n -/
structure Ap {lam : ι → ℂ} (hl : ∀ i, lam i ≠ 0) (f : ι → ℂ) (n : ℕ) (F : Ser ι) (φ : ι → Ser (ι ⊕ ι)) : Prop where
  sq : Sqr F
  bs : Bs f F
  sm : Sm φ
  nm : ∀ i, Eqn 3 (φ i) (X (Sum.inl i) + X (Sum.inr i))
  er : ∀ i, Eqn n (Err hl (SF F) φ i) 0

variable {lam f : ι → ℂ} (hl : ∀ i, lam i ≠ 0) (hf : ∀ i, f i * (lam i + (lam i)⁻¹ + 2) = 2) {g : ℝ} {T : ℕ} (g0 : 0 ≤ g) (hd : Dio lam g T) (hm : ∀ i, lam i ≠ -1)

theorem Ap.nrm {hl : ∀ i, lam i ≠ 0} {n F φ} (h : Ap hl f n F φ) : Nrm φ := fun i => (h.nm i).mono (by norm_num)

include hf g0 hd hm in
/-- **Formal step**: the order of the error can be raised by one. -/
theorem ap_step {n : ℕ} (n3 : 3 ≤ n) {F : Ser ι} {φ : ι → Ser (ι ⊕ ι)} (h : Ap hl f n F φ) : ∃ F' φ', Ap hl f (n + 1) F' φ' := by
  classical
  have nr := h.nrm
  set c : (ι →₀ ℕ) → ℂ := fun t => if 2 * t.degree = n + 1 then -coeff (jk (t, t)) (subst (el φ (pl hl φ)) (SF F)) / Mt lam t else 0
  set Δ : Ser ι := sqs c
  have Δs : Sqr Δ := sqs_sqr c
  have Δo : Eqn (n + 1) Δ 0 := fun p hp => by
    rw [map_zero]
    by_cases hN : ∃ s : ι →₀ ℕ, p = s + s
    · obtain ⟨s, rfl⟩ := hN
      rw [coeff_sqs]; exact ite_eq_right (by rw [map_add] at hp; omega)
    · exact Δs p fun s hs => hN ⟨s, hs⟩
  set F' := F + Δ
  have bs' : Bs f F' := by
    have := h.bs.add (Δo.mono (by omega : 3 ≤ n + 1)); rwa [add_zero] at this
  have sq' : Sqr F' := fun N hN => by simp only [F']; rw [map_add, h.sq N hN, Δs N hN, add_zero]
  have SO : Eqn (n + 1) (SF Δ) 0 := by
    have := Δo.SF
    rwa [show SF (0 : Ser ι) = 0 by rw [SF, subst_zero' (hasSubst_of_constantCoeff_zero (mm_zero (X0 _) (X0 _))), mul_zero]] at this
  have er1 : ∀ i, Eqn n (Err hl (SF F') φ i) 0 := fun i => by
    simp only [F']; rw [SF_add, Err_add hl nr.h0]
    have w1 := (Eqn.subst_right (a := el (mi hl φ) φ) (by rintro (s | s); exacts [mi0 hl φ nr.h0 s, nr.h0 s]) (SO.D (Sum.inr i)))
    have w2 := (Eqn.subst_right (a := el φ (pl hl φ)) (by rintro (s | s); exacts [nr.h0 s, pl0 hl φ nr.h0 s]) (SO.D (Sum.inl i)))
    rw [map_zero, subst_zero' (hs_el (mi0 hl φ nr.h0) nr.h0)] at w1
    rw [map_zero, subst_zero' (hs_el nr.h0 (pl0 hl φ nr.h0))] at w2
    have := (h.er i).add (w1.add w2)
    simpa only [add_zero, Err] using this
  have av : ∀ t : ι →₀ ℕ, 2 * t.degree = n + 1 → coeff (jk (t, t)) (subst (el φ (pl hl φ)) (SF F')) = 0 := fun t ht => by
    simp only [F']
    rw [SF_add, subst_add (hs_el nr.h0 (pl0 hl φ nr.h0)), map_add, avg_lead hl nr Δs Δo t ht, coeff_sqs]
    simp only [c]; rw [ite_eq_left ht, mul_div_cancel₀ _ (Mt_ne hl hm t), add_neg_cancel]
  have rs := res_lead hl nr (SF F') er1 av
  -- the correction of φ
  set u : ι → Ser (ι ⊕ ι) := fun i p => if p.degree = n then -coeff p (Err hl (SF F') φ i) / dv lam f i p else 0
  have cu : ∀ i p, coeff p (u i) = if p.degree = n then -coeff p (Err hl (SF F') φ i) / dv lam f i p else 0 := fun i p => rfl
  have uo : ∀ i, Eqn n (u i) 0 := fun i p hp => by rw [cu, ite_eq_right hp.ne, map_zero]
  have Esw := err_sw hl (φ := φ) nr.h0 (SmS_SF sq') h.sm
  have Esg := err_sg hl (φ := φ) nr.h0 (SmS_SF sq') h.sm
  have su : Sm u := by
    refine sm_iff.mpr ⟨fun i p => ?_, fun ε i p => ?_⟩
    · rw [cu, cu, swe_deg, ← coeff_sw, Esw]
      have : dv lam f i (swe p) = dv lam f i p := by rw [dv, dv, wt_swe, pw_neg hl, inv_inv]; ring
      rw [this]
    · rw [cu]; split_ifs
      · have := congrArg (coeff p) (Esg ε i)
        rw [sg, coeff_rescale, coeff_C_mul] at this
        rw [mul_div_assoc', mul_div_assoc', mul_neg, mul_neg, this]
      · rw [mul_zero, mul_zero]
  refine ⟨F', φ + u, sq', bs', h.sm.add su, fun i => ?_, fun i p hp => ?_⟩
  · have := (h.nm i).add ((uo i).mono n3); rwa [add_zero] at this
  · rw [map_zero]
    by_cases hp' : p.degree < n
    · have := Eqn.Err hl (SF F') nr.h0 (φ' := φ + u) (fun i => by rw [Pi.add_apply, map_add, nr.h0, ((uo i).mono (by omega : 0 + 1 ≤ n)).const, map_zero, add_zero]) (n := n)
        (fun i => by have := (Eqn.refl n (φ i)).add (uo i); rwa [add_zero] at this) i
      rw [this p hp', er1 i p hp', map_zero]
    · have pn : p.degree = n := by omega
      have ux := cu i p
      rw [ite_eq_left pn] at ux
      rw [err_lead hl bs' (by omega) nr.h0 uo i p pn, ux]
      clear_value u
      by_cases hr : wt p = -chi (Sum.inl i) ∨ wt p = -chi (Sum.inr i)
      · have : coeff p (Err hl (SF F') φ i) = 0 := by
          rcases hr with hr | hr
          · exact rs (Sum.inl i) p pn hr
          · exact rs (Sum.inr i) p pn hr
        rw [this, neg_zero, zero_div, mul_zero, add_zero]
      · rw [not_or] at hr
        rw [mul_div_cancel₀ _ (dv_ne hl hf g0 hd i p hr.1 hr.2), add_neg_cancel]

/-- the starting point φ = z + w, F = 1 + ∑ f_i x_i² -/
noncomputable def phi0 (i : ι) : Ser (ι ⊕ ι) := X (Sum.inl i) + X (Sum.inr i)
noncomputable def F00 (f : ι → ℂ) : Ser ι := 1 + ∑ i, C (f i) * X i ^ 2
theorem phi0_sm : Sm (phi0 (ι := ι)) := by
  refine ⟨fun i => ?_, fun ε i => ?_⟩
  · rw [sw_apply, phi0, subst_add hs_sw, subst_X hs_sw, subst_X hs_sw, Sum.swap_inl, Sum.swap_inr, add_comm]
  · rw [sg, phi0, map_add, resc_X, resc_X]; simp only [ev, Sum.elim_inl, Sum.elim_inr]; ring
theorem F00_sqr (f : ι → ℂ) : Sqr (F00 f) := (sqr_iff _).mpr fun ε => by
  rw [F00, map_add, map_one, map_sum]; congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, resc_C, resc_X, mul_pow, ← map_pow, sq (ev1 ε i), ev1_sq, map_one, one_mul]

include hf in
theorem ap_zero : Ap hl f 3 (F00 f) phi0 := by
  have nr : Nrm (phi0 (ι := ι)) := fun i => Eqn.refl _ _
  have bs : Bs f (F00 f) := Eqn.refl _ _
  have h0 := nr.h0
  have Esg := err_sg hl (φ := phi0) h0 (SmS_SF (F00_sqr f)) phi0_sm
  refine ⟨F00_sqr f, bs, phi0_sm, fun i => Eqn.refl _ _, fun i p hp => ?_⟩
  rw [map_zero]
  have E2 : Eqn 2 (Err hl (SF (F00 f)) phi0 i) 0 := by
    have A := (DSF_two bs (Sum.inr i)).subst_right (a := el (mi hl phi0) phi0) (by rintro (s | s); exacts [mi0 hl _ h0 s, h0 s])
    have B := (DSF_two bs (Sum.inl i)).subst_right (a := el phi0 (pl hl phi0)) (by rintro (s | s); exacts [h0 s, pl0 hl _ h0 s])
    refine (A.add B).trans (Eq.subst (motive := fun z => Eqn 2 _ z) ?_ (Eqn.refl _ _))
    have hA := hs_el (mi0 hl _ h0) h0
    have hB := hs_el h0 (pl0 hl _ h0)
    simp only [Sum.elim_inl, Sum.elim_inr, id]
    rw [subst_sub hA, subst_mul hA, subst_C, subst_add hA, subst_X hA, subst_X hA, subst_sub hB, subst_mul hB, subst_C, subst_add hB, subst_X hB, subst_X hB]
    simp only [el, Sum.elim_inl, Sum.elim_inr, mi, pl, rot_symm, rot_apply, phi0, map_add, resc_X, Pi.inv_apply, lamv, inv_inv]
    have e : (C (f i) * (C (lam i) + C (lam i)⁻¹ + 2) : Ser (ι ⊕ ι)) = 2 := by
      have := congrArg (C (σ := ι ⊕ ι)) (hf i)
      rw [map_mul, map_add, map_add] at this
      rwa [show (C (2 : ℂ) : Ser (ι ⊕ ι)) = 2 by rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]; norm_num] at this
    linear_combination (X (Sum.inl i) + X (Sum.inr i)) * e
  by_cases h2 : p.degree < 2
  · rw [E2 p h2, map_zero]
  · have d2 : p.degree = 2 := by omega
    have := congrArg (coeff p) (Esg (fun _ => -1) i)
    rw [sg, coeff_rescale, coeff_C_mul] at this
    have e1 : (p.prod fun s k => ev (fun _ : ι => (-1 : ℤˣ)) s ^ k) = 1 := by
      have : ∀ s, ev (fun _ : ι => (-1 : ℤˣ)) s = -1 := by rintro (s | s) <;> simp [ev]
      simp only [this]
      rw [Finsupp.prod, prod_pow_eq_pow_sum, show ∑ s ∈ p.support, p s = p.degree from rfl, d2]; norm_num
    rw [e1] at this
    simp only [ev, Sum.elim_inl, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at this
    linear_combination this / 2

include hf g0 hd hm in
/-- **Polynomial approximate solutions of any order.** -/
theorem ap_exists (n : ℕ) (n3 : 3 ≤ n) : ∃ F φ, Ap hl f n F φ ∧ (∃ m, tr' m F = F ∧ ∀ i, tr' m (φ i) = φ i) := by
  have : ∃ F φ, Ap hl f n F φ := by
    induction n, n3 using Nat.le_induction with
    | base => exact ⟨_, _, ap_zero hl hf⟩
    | succ n hn ih => obtain ⟨F, φ, h⟩ := ih; exact ap_step hl hf g0 hd hm hn h
  obtain ⟨F, φ, h⟩ := this
  have tt : ∀ {β : Type _} (F : Ser β), tr' (n + 1) (tr' (n + 1) F) = tr' (n + 1) F := fun F => by
    ext p; rw [coeff_tr', coeff_tr']; split_ifs <;> rfl
  have e1 := tr'_eqn (n + 1) F
  have e2 := fun i => tr'_eqn (n + 1) (φ i)
  have z0 : ∀ i, constantCoeff (tr' (n + 1) (φ i)) = 0 := fun i => by rw [(e2 i).const, h.nrm.h0]
  refine ⟨tr' (n + 1) F, fun i => tr' (n + 1) (φ i), ⟨tr'_sqr h.sq _, (e1.mono (by omega)).trans h.bs, tr'_sm h.sm _, fun i => ((e2 i).mono (by omega)).trans (h.nm i), fun i => ?_⟩, n + 1, tt F, fun i => tt (φ i)⟩
  refine Eqn.trans ?_ (h.er i)
  refine (Eqn.Err hl (SF (tr' (n + 1) F)) h.nrm.h0 z0 (fun i => (e2 i).mono (by omega)) i).trans ?_
  have S1 := e1.SF
  exact ((S1.D _).subst_right (by rintro (s | s); exacts [mi0 hl φ h.nrm.h0 s, h.nrm.h0 s])).add ((S1.D _).subst_right (by rintro (s | s); exacts [h.nrm.h0 s, pl0 hl φ h.nrm.h0 s]))
end Treschev.N
#print axioms Treschev.N.ap_exists
