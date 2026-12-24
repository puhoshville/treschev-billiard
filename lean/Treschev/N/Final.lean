import Treschev.N.BridgeEq
import Treschev.N.MainN
/-! # Treschev's conjecture

`treschev_conjecture : Treschev.Conj.TreschevConjecture`. The statement is in `Conjecture.lean`, which imports only Mathlib. -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Convergence -/
theorem cv_of_conv {β : Type*} {F : Ser β} (h : Converges F) : Cv F := by
  obtain ⟨r, r0, hr⟩ := h
  refine ⟨r, r0, ?_⟩
  have e : ∀ N : β →₀ ℕ, ‖coeff N F‖ₑ * Pd r N = ENNReal.ofReal (‖coeff N F‖ * r ^ N.degree) := fun N => by
    rw [Pd, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_pow r0.le, ofReal_norm]
  rw [nc, tsum_congr e]
  exact hr.tsum_ofReal_ne_top
theorem cv_scale {F : Ser (ι ⊕ ι)} (h : Cv F) (T : ι ⊕ ι → ℂ) : Cv (rescale T F) := by
  rw [rescale_eq_subst]
  have e : (T • (X : ι ⊕ ι → Ser (ι ⊕ ι))) = fun s => C (T s) * X s := funext fun s => by rw [Pi.smul_apply', smul_eq_C_mul]
  rw [e]
  exact h.subst (fun s => (Cv.C _).mul (Cv.X s)) fun s => by rw [map_mul, constantCoeff_X, mul_zero]

/-! ### The Diophantine condition -/
omit [DecidableEq ι] in
theorem l1_cast (s : ι → ℤ) : (l1 s : ℝ) = ∑ i, |(s i : ℝ)| := by
  rw [l1]; push_cast; exact sum_congr rfl fun i _ => by rw [Nat.cast_natAbs, Int.cast_abs]
omit [DecidableEq ι] in
theorem l1_pos {s : ι → ℤ} (hs : s ≠ 0) : (1 : ℝ) ≤ l1 s := by
  have : 1 ≤ l1 s := by
    by_contra h
    have h0 : l1 s = 0 := by omega
    exact hs (funext fun i => by have := (sum_eq_zero_iff.mp h0) i (mem_univ i); simpa using this)
  exact_mod_cast this
/-- the change of sign λ ↦ -λ -/
theorem dio_neg {ls : ι → ℂ} (hn : ∀ i, ‖ls i‖ = 1) {γ τ : ℝ}
    (hd : ∀ s : ι → ℤ, s ≠ 0 → γ * (∑ i, |(s i : ℝ)|) ^ (-τ) ≤ ‖∏ i, ls i ^ s i - 1‖) (s : ι → ℤ) (hs : s ≠ 0) :
    (γ * 2 ^ (-τ) / 2) * (l1 s : ℝ) ^ (-τ) ≤ ‖∏ i, (-ls i) ^ s i - 1‖ := by
  set x := ∏ i, (-ls i) ^ s i
  have nx : ‖x‖ = 1 := by simp only [x]; rw [norm_prod]; exact prod_eq_one fun i _ => by rw [norm_zpow, norm_neg, hn, one_zpow]
  have x2 : ∏ i, ls i ^ (s + s) i = x ^ 2 := by
    simp only [x]; rw [← prod_pow]
    refine prod_congr rfl fun i _ => ?_
    have h0 : ls i ≠ 0 := ne_of_norm hn i
    rw [Pi.add_apply, zpow_add₀ h0, ← mul_zpow, ← neg_mul_neg, mul_zpow, sq]
  have hs2 : s + s ≠ 0 := fun h => hs (funext fun i => by have := congrFun h i; simp only [Pi.add_apply, Pi.zero_apply] at this ⊢; omega)
  have b := hd (s + s) hs2
  have e : ∑ i, |((s + s) i : ℝ)| = 2 * l1 s := by
    rw [l1_cast, mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply]; push_cast; rw [← two_mul, abs_mul, abs_two]
  rw [e, x2, Real.mul_rpow two_pos.le (by have := l1_pos hs; linarith)] at b
  have c : ‖x ^ 2 - 1‖ ≤ 2 * ‖x - 1‖ := by
    rw [show x ^ 2 - 1 = (x + 1) * (x - 1) by ring, norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by rw [nx, norm_one]; norm_num)) (norm_nonneg _)
  nlinarith [b, c]
theorem dio_of {lam : ι → ℂ} {γ τ : ℝ} (hγ : 0 < γ) (hd : ∀ s : ι → ℤ, s ≠ 0 → γ * (l1 s : ℝ) ^ (-τ) ≤ ‖∏ i, lam i ^ s i - 1‖) :
    Dio lam γ⁻¹ ⌈max τ 0⌉₊ := fun s hs => by
  have l1' := l1_pos hs
  have lp : (0 : ℝ) < l1 s := by linarith
  have a : (l1 s : ℝ) ^ τ ≤ (l1 s : ℝ) ^ ⌈max τ 0⌉₊ := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le l1' ((le_max_left _ _).trans (Nat.le_ceil _))
  have b := hd s hs
  calc (1 : ℝ) = γ⁻¹ * (l1 s : ℝ) ^ τ * (γ * (l1 s : ℝ) ^ (-τ)) := by
        rw [Real.rpow_neg lp.le]; have := (Real.rpow_pos_of_pos lp τ).ne'; field_simp
    _ ≤ γ⁻¹ * (l1 s : ℝ) ^ ⌈max τ 0⌉₊ * ‖pw lam s - 1‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left a (inv_pos.mpr hγ).le) b (by have := Real.rpow_pos_of_pos lp (-τ); positivity) (by positivity)

/-! ### Scaling the support function -/
theorem SF_smul (c : ℂ) (F : Ser ι) : SF (C c * F) = C c * SF F := by
  rw [SF, SF, subst_mul (hasSubst_of_constantCoeff_zero (mm_zero (X0 _) (X0 _))), subst_C]; ring
theorem Err_smul {lam : ι → ℂ} (hl : ∀ i, lam i ≠ 0) {φ : ι → Ser (ι ⊕ ι)} (h0 : ∀ i, constantCoeff (φ i) = 0) (c : ℂ) (F : Ser ι) (i) :
    Err hl (SF (C c * F)) φ i = C c * Err hl (SF F) φ i := by
  rw [SF_smul, Err, Err, D_Cmul, D_Cmul, subst_mul (hs_el (mi0 hl φ h0) h0), subst_mul (hs_el h0 (pl0 hl φ h0)), subst_C, subst_C]; ring
theorem sqr_smul {F : Ser ι} (h : Sqr F) (c : ℂ) : Sqr (C c * F) := fun N hN => by rw [coeff_C_mul, h N hN, mul_zero]
omit [Fintype ι] in
theorem q2_smul (c : ℂ) (F : Ser ι) (i) : q2 (C c * F) i = c * q2 F i := coeff_C_mul _ _ _
theorem bs_q2 {f : ι → ℂ} {F : Ser ι} (h : Bs f F) (i) : q2 F i = f i := by
  have e : Finsupp.single i 1 + Finsupp.single i 1 = Finsupp.single i 2 := by rw [← Finsupp.single_add]
  have n0 : Finsupp.single i 2 ≠ (0 : ι →₀ ℕ) := by simp
  rw [q2, h _ (by rw [e, Finsupp.degree_single]; norm_num), e, map_add, coeff_one, ite_eq_right n0, map_sum, sum_eq_single i, coeff_C_mul, coeff_X_pow, ite_eq_left rfl]
  · ring
  · intro j _ hj
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right, mul_zero]
    intro h; have := DFunLike.congr_fun h i; simp [Finsupp.single_apply, hj] at this
  · intro h; exact absurd (mem_univ i) h

/-! ### Symmetries of the impact points -/
theorem swe_eq (p : ι ⊕ ι →₀ ℕ) : p.mapDomain Sum.swap = swe p := by
  ext s
  rw [swe_apply]
  have inj : Function.Injective (Sum.swap : ι ⊕ ι → ι ⊕ ι) := Function.LeftInverse.injective Sum.swap_swap
  have := Finsupp.mapDomain_apply_of_injective inj p s.swap
  rwa [Sum.swap_swap] at this
theorem sg_neg_one (F : Ser (ι ⊕ ι)) : sg (fun _ => -1) F = ng F := by
  rw [sg, ng]; congr 2; funext s; rcases s with s | s <;> simp [ev]
theorem sm_odd {φ : ι → Ser (ι ⊕ ι)} (h : Sm φ) (i) (p : ι ⊕ ι →₀ ℕ) (hp : Even p.degree) : coeff p (φ i) = 0 := by
  refine (ng_odd_iff _).mp ?_ p hp
  rw [← sg_neg_one, h.sg]; simp [ev]
section
variable {lam : ι → ℂ} (hn : ∀ i, ‖lam i‖ = 1) (hl : ∀ i, lam i ≠ 0) {φ : ι → Ser (ι ⊕ ι)} (h0 : ∀ i, constantCoeff (φ i) = 0)
include h0
theorem bt_odd {G : Ser ι} (hq : Sqr G) (o : ∀ i, ng (φ i) = -φ i) (i) : ng (bt G (mi hl φ) φ i) = -bt G (mi hl φ) φ i := by
  have m0 := mi0 hl φ h0
  have om := ng_mm m0 h0 (fun i => by rw [mi, ng_rot_symm, o, map_neg]) o
  rw [bt, ng_subst (mm_zero m0 h0) om, ng_D hq, subst_neg' (hasSubst_of_constantCoeff_zero (mm_zero m0 h0))]
include hn in
theorem bt_real {G : Ser ι} (hG : cj G = G) (r : ∀ i, sw (cj (φ i)) = φ i) (i) : sw (cj (bt G (mi hl φ) φ i)) = bt G (mi hl φ) φ i := by
  have m0 := mi0 hl φ h0
  have hm := hasSubst_of_constantCoeff_zero (mm_zero m0 h0)
  have c0 : ∀ i, constantCoeff (cj (φ i)) = 0 := fun i => by rw [const_cj, h0, map_zero]
  have cm0 : ∀ i, constantCoeff (cj (mi hl φ i)) = 0 := fun i => by rw [const_cj, m0, map_zero]
  have rm : ∀ i, sw (cj (mi hl φ i)) = mi hl φ i := fun i => by
    rw [mi, cj_rot_symm hn hl, sw_rot, r]
  have w : ∀ l, sw (mm (fun i => cj (mi hl φ i)) (fun i => cj (φ i)) l) = mm (mi hl φ) φ l := fun l => by
    have := mm_map (a := fun s : ι ⊕ ι => (X s.swap : Ser (ι ⊕ ι))) (fun _ => constantCoeff_X _) cm0 c0 l
    simp only [← sw_apply, rm, r] at this; exact this
  have cm : ∀ l, cj (mm (mi hl φ) φ l) = mm (fun i => cj (mi hl φ i)) (fun i => cj (φ i)) l := cj_mm m0 h0
  rw [bt, cj_subst hm, cj_D, hG, sw_subst (hasSubst_of_constantCoeff_zero fun i => by rw [cm]; exact mm_zero cm0 c0 i)]
  simp only [cm, w]
theorem bt_lin {G : Ser ι} (hq : Sqr G) {u v : ι → ℂ} (L : ∀ i, Eqn 2 (φ i) (C (u i) * X (Sum.inl i) + C (v i) * X (Sum.inr i))) (j) :
    Eqn 2 (bt G (mi hl φ) φ j) (C (q2 G j * (u j * (1 + (lam j)⁻¹))) * X (Sum.inl j) + C (q2 G j * (v j * (1 + lam j))) * X (Sum.inr j)) := by
  have m0 := mi0 hl φ h0
  have hm := hasSubst_of_constantCoeff_zero (mm_zero m0 h0)
  have A := (grad_lin hq j).subst_right (mm_zero m0 h0)
  rw [subst_mul hm, subst_C, subst_X hm] at A
  have M : Eqn 2 (mi hl φ j) (C (u j * (lam j)⁻¹) * X (Sum.inl j) + C (v j * lam j) * X (Sum.inr j)) := by
    have := (L j).rescale (lamv lam)⁻¹
    rw [map_add, map_mul, map_mul, resc_C, resc_C, resc_X, resc_X, ← rot_symm hl] at this
    refine this.trans (Eq.subst (motive := fun z => Eqn 2 _ z) ?_ (Eqn.refl 2 _))
    simp only [lamv, Pi.inv_apply, Sum.elim_inl, Sum.elim_inr, inv_inv, map_mul]; ring
  have B := ((mm_three m0 h0 j).mono (by norm_num : 2 ≤ 3)).trans ((Eqn.refl 2 (C (1 / 2 : ℂ))).mul (M.add (L j)))
  refine A.trans (((Eqn.refl 2 (C (2 * q2 G j))).mul B).trans (Eq.subst (motive := fun z => Eqn 2 _ z) ?_ (Eqn.refl 2 _)))
  have c : (C (2 : ℂ) : Ser (ι ⊕ ι)) * C (1 / 2) = 1 := by rw [← map_mul]; norm_num
  simp only [map_mul, map_add, map_one]
  linear_combination C (q2 G j) * (C (u j) * C (lam j)⁻¹ * X (Sum.inl j) + C (v j) * C (lam j) * X (Sum.inr j) + (C (u j) * X (Sum.inl j) + C (v j) * X (Sum.inr j))) * c
end

/-- **Existence, for arbitrary half-axes a.** -/
theorem exists_point {lam : ι → ℂ} (hn : ∀ i, ‖lam i‖ = 1) {ls : ι → ℂ} (e : ∀ i, lam i = -ls i) {q : ι → ℂ} (hf : ∀ i, q i * (lam i + (lam i)⁻¹ + 2) = 2)
    (hm : ∀ i, lam i ≠ -1) {g : ℝ} {T : ℕ} (g0 : 0 ≤ g) (hd : Dio lam g T) {F : Ser ι} {φ : ι → Ser (ι ⊕ ι)} (sol : Solution (ne_of_norm hn) F φ)
    (cF : Cv F) (rF : cj F = F) (sm : Sm φ) (cφ : ∀ i, Cv (φ i)) {f₀ : ℝ} (hf₀ : f₀ < 0) {ξ : ι → Ser ι} {K : Ser ι} {f : MvPowerSeries ι ℝ}
    (x0 : ∀ i, constantCoeff (ξ i) = 0) (h2 : ∀ i, subst (fun j => D j (C ((-f₀ : ℝ) : ℂ) * F)) (ξ i) = X i)
    (hK : K = subst ξ (C ((-f₀ : ℝ) : ℂ) * F) - ∑ i, ξ i * X i) (dK : ∀ i, D i K = -ξ i) (sK : Sqr K)
    (kK : constantCoeff K = constantCoeff (C ((-f₀ : ℝ) : ℂ) * F)) (fK : cx f = -K) (a : ι → ℝ) (ha : ∀ j, 0 < a j) :
    ∃ χ, Treschev.Conj.IsFormalSolution ls f₀ a f χ ∧ ∀ j, Treschev.Conj.IsConvergent (χ j) := by
  have hl := ne_of_norm hn
  have B := sol_bs hl hf sol.even sol.one sol.lin sol.eq
  obtain ⟨ψ, nψ, cψ, hψ, rn, oψ⟩ := exists_normal hl g0 hd sol.lin cφ sol.eq (sm_odd sm)
  have rψ := normal_real hl hf g0 hd hn B rF nψ hψ rn
  set c : ℂ := ((-f₀ : ℝ) : ℂ)
  have c0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  set G := C c * F
  have sG : Sqr G := sqr_smul sol.even c
  have rG : cj G = G := by
    ext N; have := congrArg (coeff N) rF
    rw [coeff_cj] at this; simp only [G]; rw [coeff_cj, coeff_C_mul, map_mul, this]; simp only [c]; rw [Complex.conj_ofReal]
  have qG : ∀ i, q2 G i = c * q i := fun i => by simp only [G]; rw [q2_smul, bs_q2 B]
  have q0 : ∀ i, q i ≠ 0 := fun i h => by have := hf i; rw [h, zero_mul] at this; norm_num at this
  have hG : ∀ i, q2 G i ≠ 0 := fun i => by rw [qG]; exact mul_ne_zero c0 (q0 i)
  have hm2 : ∀ i, 1 + (lam i)⁻¹ ≠ 0 := fun i h => hm i (by have := hl i; field_simp at h; linear_combination h)
  -- the scale
  set t : ι → ℂ := fun j => a j / (q2 G j * (1 + (lam j)⁻¹))
  set Θ : ι ⊕ ι → ℂ := Sum.elim t fun i => starRingEnd ℂ (t i)
  set ω : ι → Ser (ι ⊕ ι) := fun j => rescale Θ (ψ j)
  have w0 : ∀ i, constantCoeff (ω i) = 0 := fun i => by simp only [ω]; rw [const_rescale, nψ.h0]
  have Lω : ∀ i, Eqn 2 (ω i) (C (t i) * X (Sum.inl i) + C (starRingEnd ℂ (t i)) * X (Sum.inr i)) := fun i => by
    have := (nψ i).rescale Θ
    rwa [map_add, resc_X, resc_X] at this
  have oω : ∀ i, ng (ω i) = -ω i := fun i => (ng_odd_iff _).mpr fun p hp => by simp only [ω]; rw [coeff_rescale, oψ i p hp, mul_zero]
  have rω : ∀ i, sw (cj (ω i)) = ω i := fun i => by
    ext p
    have h := congrArg (coeff p) (rψ i)
    rw [coeff_sw, coeff_cj] at h
    simp only [ω]
    rw [coeff_sw, coeff_cj, coeff_rescale, coeff_rescale, map_mul, h, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_prod]
    congr 1
    refine Fintype.prod_equiv (Equiv.sumComm ι ι) _ _ fun s => ?_
    rcases s with s | s <;> simp [swe_apply, Θ]
  have Eω : ∀ i, Err hl (SF G) ω i = 0 := fun i => by
    set Q : ι ⊕ ι → Ser (ι ⊕ ι) := fun s => C (Θ s) * X s
    have Q0 : ∀ s, constantCoeff (Q s) = 0 := fun s => by simp only [Q]; rw [map_mul, constantCoeff_X, mul_zero]
    have rQ : ∀ s, rot hl (Q s) = C (lamv lam s) * Q s := fun s => by simp only [Q]; rw [map_mul, rot_apply, rot_apply, resc_C, resc_X]; ring
    have eQ : ω = fun j => subst Q (ψ j) := funext fun j => by
      simp only [ω]; rw [rescale_eq_subst]; congr 1; funext s; rw [Pi.smul_apply', smul_eq_C_mul]
    have E := gauge_err hl Q0 rQ (SF F) nψ.h0 i
    rw [← eQ, hψ, subst_zero' (hasSubst_of_constantCoeff_zero Q0)] at E
    simp only [G]; rw [Err_smul hl w0, E, mul_zero]
  have v0 : ∀ i, constantCoeff (D i G) = 0 := fun i => by rw [(grad_lin sG i).const (n := 1), map_mul, constantCoeff_X, mul_zero]
  have kc : constantCoeff K = c := by rw [kK, map_mul, sol.one, mul_one, constantCoeff_C]
  have conj := forward hl sG v0 h2 x0 hK dK sK w0 oω Eω e fK kc
  have Lχ := bt_lin hl w0 sG Lω
  have oχ := bt_odd hl w0 sG oω
  have rχ := bt_real hn hl w0 rG rω
  refine ⟨bt G (mi hl ω) ω, ⟨fun N ⟨i, hi⟩ => ?_, ?_, fun j => (ng_odd_iff _).mp (oχ j), fun j N => ?_, fun j => ?_, fun j i hij => ?_, conj⟩, fun j => ?_⟩
  · have h := congrArg (coeff N) fK
    rw [coeff_cx, map_neg, sK N fun s hs => ?_, neg_zero] at h
    · exact_mod_cast h
    · have := DFunLike.congr_fun hs i
      rw [Finsupp.add_apply] at this
      obtain ⟨k, hk⟩ := hi; omega
  · have h := congrArg (coeff 0) fK
    rw [coeff_cx, map_neg, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, kc] at h
    simp only [c] at h
    have h' : ((constantCoeff f : ℝ) : ℂ) = (f₀ : ℂ) := by rw [h]; push_cast; ring
    exact_mod_cast h'
  · have h := congrArg (coeff N) (rχ j)
    rw [coeff_sw, coeff_cj] at h
    rw [swe_eq, ← h, Complex.conj_conj]
  · rw [Lχ j _ (by simp), coeff_two]; simp only [t]
    rw [← mul_assoc, mul_comm (q2 G j), mul_assoc]; exact div_mul_cancel₀ _ (mul_ne_zero (hG j) (hm2 j))
  · rw [Lχ j _ (by simp), map_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X, ite_eq_right, ite_eq_right]
    · simp
    · intro h; have := DFunLike.congr_fun h (Sum.inl i); simp at this
    · intro h; have := DFunLike.congr_fun h (Sum.inl i); simp [Finsupp.single_apply, hij.symm] at this
  · have cω : ∀ i, Cv (ω i) := fun i => cv_scale (cψ i) Θ
    have cm : ∀ i, Cv (mi hl ω i) := fun i => by rw [mi, rot_symm]; exact cv_scale (cω i) _
    have cG : Cv G := (Cv.C c).mul cF
    exact conv_of_cv ((cG.D j).subst (Cv.mm cm cω (mi0 hl ω w0) w0) (mm_zero (mi0 hl ω w0) w0))

/-- **Treschev's conjecture**, in every dimension n ≥ 1. -/
theorem treschev_conjecture : Treschev.Conj.TreschevConjecture := fun n ls n0 hns ⟨γ, τ, hγ, hds⟩ f₀ hf₀ => by
  haveI : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  set lam : Fin n → ℂ := fun i => -ls i
  have e : ∀ i, lam i = -ls i := fun _ => rfl
  have hn : ∀ i, ‖lam i‖ = 1 := fun i => by rw [e, norm_neg, hns]
  have hl := ne_of_norm hn
  have γ' : 0 < γ * 2 ^ (-τ) / 2 := by have := Real.rpow_pos_of_pos two_pos (-τ); positivity
  have hd := dio_neg hns hds
  obtain ⟨F, cF, iF, ⟨φ, sol, sm, cφ⟩, un⟩ := treschev_n hn γ' hd
  have D' := dio_of γ' hd
  have g0 := (inv_pos.mpr γ').le
  have hm : ∀ i, lam i ≠ -1 := fun i h => by
    refine dio_ne g0 D' (s := chi (Sum.inl i) + chi (Sum.inl i)) (fun e => ?_) ?_
    · have := congrFun e i; simp [chi] at this
    · rw [pw_add hl, pw_chi hl]; simp only [lamv, Sum.elim_inl]; rw [h]; norm_num
  set q : Fin n → ℂ := fun i => 2 / (lam i + (lam i)⁻¹ + 2)
  have hf : ∀ i, q i * (lam i + (lam i)⁻¹ + 2) = 2 := fun i => by
    refine div_mul_cancel₀ _ fun h => hm i ?_
    have h0 := hl i
    have : (lam i + 1) ^ 2 = 0 := by field_simp at h; linear_combination h
    linear_combination pow_eq_zero_iff two_ne_zero |>.mp this
  have rF : cj F = F := by ext N; rw [coeff_cj]; exact Complex.conj_eq_iff_im.mpr (iF N)
  have B := sol_bs hl hf sol.even sol.one sol.lin sol.eq
  set c : ℂ := ((-f₀ : ℝ) : ℂ)
  have c0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have sG : Sqr (C c * F) := sqr_smul sol.even c
  have hG : ∀ i, q2 (C c * F) i ≠ 0 := fun i h => by
    rw [q2_smul, bs_q2 B] at h
    have := hf i; rw [(mul_eq_zero.mp h).resolve_left c0, zero_mul] at this; norm_num at this
  obtain ⟨ξ, K, x0, h1, h2, hK, dK, sK, kK, cK, rK⟩ := legendre sG hG
  have cvK := cK ((Cv.C c).mul (cv_of_conv cF))
  have rK' := rK (by rw [map_mul, rF]; congr 1; ext N; rw [coeff_cj, coeff_C]; split_ifs <;> simp [c])
  set f : MvPowerSeries (Fin n) ℝ := fun N => -(coeff N K).re
  have fc : ∀ N, coeff N f = -(coeff N K).re := fun _ => rfl
  have fK : cx f = -K := by
    ext N
    have := congrArg (coeff N) rK'
    rw [coeff_cj] at this
    rw [coeff_cx, fc, map_neg, Complex.ofReal_neg, Complex.conj_eq_iff_re.mp this]
  refine ⟨f, ?_, fun a ha => exists_point hn e hf hm g0 D' sol (cv_of_conv cF) rF sm (fun i => cv_of_conv (cφ i)) hf₀ x0 h2 hK dK sK kK fK a ha, fun a f' χ' ha h => ?_⟩
  · obtain ⟨r, r0, hr⟩ := conv_of_cv cvK
    refine ⟨r, r0, hr.congr fun N => ?_⟩
    have := congrArg (coeff N) fK
    rw [coeff_cx, map_neg] at this
    rw [← norm_neg, ← this, Complex.norm_real]
  · obtain ⟨G', φ', sG', kG', nφ', hE', rec⟩ := backward hl hm e hf₀ ha h
    have ci : (C c : Ser (Fin n)) * C c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ c0, map_one]
    have E := un (C c⁻¹ * G') φ' ⟨sqr_smul sG' _, by rw [map_mul, constantCoeff_C, kG']; exact inv_mul_cancel₀ c0, nφ', fun i => by rw [Err_smul hl nφ'.h0, hE', mul_zero]⟩
    have eG : G' = C c * F := by rw [← E, ← mul_assoc, ci, one_mul]
    refine cx_inj ?_
    rw [fK]
    exact rec ξ K x0 (by rw [eG]; exact h1) (by rw [eG]; exact hK)
end Treschev.N
#print axioms Treschev.N.treschev_conjecture
