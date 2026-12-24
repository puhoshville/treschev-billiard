import Treschev.N.Conv
/-! # n dimensions: coefficientwise limits -/
open Finset MvPowerSeries Filter Topology
open scoped ENNReal
namespace Treschev.N
section
variable {β κ : Type*}
/-- coefficientwise convergence -/
def Cvg (f : ℕ → Ser β) (g : Ser β) : Prop := ∀ p, Tendsto (fun k => coeff p (f k)) atTop (𝓝 (coeff p g))
theorem Cvg.const (g : Ser β) : Cvg (fun _ => g) g := fun _ => tendsto_const_nhds
theorem Cvg.add {f f' : ℕ → Ser β} {g g' : Ser β} (h : Cvg f g) (h' : Cvg f' g') : Cvg (fun k => f k + f' k) (g + g') := fun p => by
  simp only [map_add]; exact (h p).add (h' p)
theorem Cvg.mul {f f' : ℕ → Ser β} {g g' : Ser β} (h : Cvg f g) (h' : Cvg f' g') : Cvg (fun k => f k * f' k) (g * g') := fun p => by
  classical
  simp only [coeff_mul]; exact tendsto_finsetSum _ fun q _ => (h _).mul (h' _)
theorem Cvg.pow {f : ℕ → Ser β} {g : Ser β} (h : Cvg f g) (n : ℕ) : Cvg (fun k => f k ^ n) (g ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Cvg.const _
  | succ n ih => simp only [pow_succ]; exact ih.mul h
theorem Cvg.prod {f : κ → ℕ → Ser β} {g : κ → Ser β} (s : Finset κ) (h : ∀ i, Cvg (f i) (g i)) : Cvg (fun k => ∏ i ∈ s, f i k) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Cvg.const _
  | insert a s ha ih => simp only [prod_insert ha]; exact (h a).mul ih
theorem Cvg.resc {f : ℕ → Ser β} {g : Ser β} (h : Cvg f g) (a : β → ℂ) : Cvg (fun k => rescale a (f k)) (rescale a g) := fun p => by
  simp only [coeff_rescale]; exact (h p).const_mul _
theorem Cvg.D {f : ℕ → Ser β} {g : Ser β} (h : Cvg f g) (i : β) : Cvg (fun k => D i (f k)) (D i g) := fun p => by
  simp only [coeff_D]; exact (h _).mul_const _
theorem deg_fin [Finite β] (m : ℕ) : {p : β →₀ ℕ | p.degree ≤ m}.Finite := by
  classical
  haveI := Fintype.ofFinite β
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ : β => m)).subset fun p hp i => ?_
  have : p i ≤ p.degree := by rw [Finsupp.degree_eq_sum]; exact single_le_sum (f := fun i => p i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact this.trans hp
theorem coeff_subst_fin [Fintype κ] {a : κ → Ser β} (a0 : ∀ i, constantCoeff (a i) = 0) (F : Ser κ) (p : β →₀ ℕ) :
    coeff p (subst a F) = ∑ N ∈ (deg_fin (β := κ) p.degree).toFinset, coeff N F * coeff p (∏ i, a i ^ N i) := by
  classical
  have ha := hasSubst_of_constantCoeff_zero a0
  have := (Loc.sb ha).coeff_sum p F (deg_fin (β := κ) p.degree).toFinset fun N hN => by
    have : ¬N.degree ≤ p.degree := by simpa using hN
    rw [sb_mono, ord_prod a0 N.degree N rfl p (by omega), map_zero, mul_zero]
  simp only [sb_mono] at this
  rwa [sb_apply] at this
theorem Cvg.subst [Fintype κ] {F : ℕ → Ser κ} {G : Ser κ} (h : Cvg F G) {a : ℕ → κ → Ser β} {b : κ → Ser β} (ha : ∀ i, Cvg (fun k => a k i) (b i))
    (a0 : ∀ k i, constantCoeff (a k i) = 0) (b0 : ∀ i, constantCoeff (b i) = 0) : Cvg (fun k => subst (a k) (F k)) (subst b G) := fun p => by
  simp only [coeff_subst_fin (a0 _), coeff_subst_fin b0]
  exact tendsto_finsetSum _ fun N _ => (h N).mul (Cvg.prod univ (fun i => (ha i).pow (N i)) p)
theorem Cvg.rel {f : ℕ → Ser β} {g : Ser β} (h : Cvg f g) {n : ℕ} {c : Ser β} (e : ∀ k, Eqn n (f k) c) : Eqn n g c := fun p hp =>
  tendsto_nhds_unique (h p) (by simp only [e _ p hp]; exact tendsto_const_nhds)

/-- a sequence with summable increments and bounded norms has a limit with the same bound -/
theorem cauchy_lim {P : (β →₀ ℕ) → ℝ≥0∞} (P0 : ∀ p, P p ≠ 0) (Pt : ∀ p, P p ≠ ⊤) {f : ℕ → Ser β} {d : ℕ → ℝ≥0∞} (hd : ∑' k, d k ≠ ⊤)
    (h : ∀ k, nc P (f (k + 1) - f k) ≤ d k) {M : ℝ≥0∞} (hM : ∀ k, nc P (f k) ≤ M) : ∃ g, Cvg f g ∧ nc P g ≤ M := by
  have c : ∀ p, ∃ l, Tendsto (fun k => coeff p (f k)) atTop (𝓝 l) := fun p => by
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_edist_le_of_tsum_ne_top (fun k => (P p)⁻¹ * d k) (fun k => ?_) (by rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (P0 p)) hd))
    rw [edist_comm, edist_eq_enorm_sub, ← map_sub]
    have := (nc_coeff (P := P) (f (k + 1) - f k) p).trans (h k)
    calc _ = (P p)⁻¹ * (‖coeff p (f (k + 1) - f k)‖ₑ * P p) := by rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel (P0 p) (Pt p), mul_one]
      _ ≤ _ := mul_le_mul' le_rfl this
  choose l hl using c
  refine ⟨fun p => l p, hl, ?_⟩
  change ∑' p, ‖l p‖ₑ * P p ≤ M
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  refine le_of_tendsto' (f := fun k => ∑ p ∈ s, ‖coeff p (f k)‖ₑ * P p) (x := atTop) ?_ fun k => (ENNReal.sum_le_tsum s).trans (hM k)
  exact tendsto_finsetSum _ fun p _ => ENNReal.Tendsto.mul_const ((continuous_enorm.tendsto _).comp (hl p)) (Or.inr (Pt p))
end

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem cvg_SF {F : ℕ → Ser ι} {G : Ser ι} (h : Cvg F G) : Cvg (fun k => SF (F k)) (SF G) :=
  (Cvg.const _).mul (h.subst (a := fun _ => mm (fun i => X (Sum.inl i)) fun i => X (Sum.inr i)) (fun _ => Cvg.const _) (fun _ => mm_zero (X0 _) (X0 _)) (mm_zero (X0 _) (X0 _)))
theorem cvg_Err {lam : ι → ℂ} (hl : ∀ i, lam i ≠ 0) {F : ℕ → Ser ι} {G : Ser ι} (h : Cvg F G) {φ : ℕ → ι → Ser (ι ⊕ ι)} {ψ : ι → Ser (ι ⊕ ι)} (hφ : ∀ i, Cvg (fun k => φ k i) (ψ i))
    (h0 : ∀ k i, constantCoeff (φ k i) = 0) (h0' : ∀ i, constantCoeff (ψ i) = 0) (i : ι) : Cvg (fun k => Err hl (SF (F k)) (φ k) i) (Err hl (SF G) ψ i) :=
  (((cvg_SF h).D _).subst (a := fun k => el (mi hl (φ k)) (φ k)) (by rintro (s | s); exacts [(hφ s).resc _, hφ s])
    (fun k => by rintro (s | s); exacts [mi0 hl _ (h0 k) s, h0 k s]) (by rintro (s | s); exacts [mi0 hl _ h0' s, h0' s])).add
  (((cvg_SF h).D _).subst (a := fun k => el (φ k) (pl hl (φ k))) (by rintro (s | s); exacts [hφ s, (hφ s).resc _])
    (fun k => by rintro (s | s); exacts [h0 k s, pl0 hl _ (h0 k) s]) (by rintro (s | s); exacts [h0' s, pl0 hl _ h0' s]))
omit [DecidableEq ι] in
theorem Wn_ne {ρ : ℝ} (h : 0 < ρ) (N : ι →₀ ℕ) : Wn ρ N ≠ 0 := by
  rw [Wn, ne_eq, ENNReal.ofReal_eq_zero, not_le, W]; exact mul_pos (pow_pos h _) (Real.sqrt_pos.mpr (w_pos N))
omit [DecidableEq ι] in
theorem Wb_ne {ρ : ℝ} (h : 0 < ρ) (N : ι ⊕ ι →₀ ℕ) : Wb ρ N ≠ 0 := Wn_ne h _
end Treschev.N
#print axioms Treschev.N.cvg_Err
#print axioms Treschev.N.cauchy_lim
