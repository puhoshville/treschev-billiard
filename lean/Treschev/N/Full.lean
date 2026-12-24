import Treschev.N.StepP
/-! # n dimensions: the full step — the new error is at most C δ^{-m} ϵ² -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Eqn.Err {lam : ι → ℂ} (hl : ∀ i, lam i ≠ 0) (S : Ser (ι ⊕ ι)) {φ φ' : ι → Ser (ι ⊕ ι)} (h0 : ∀ i, constantCoeff (φ i) = 0) (h0' : ∀ i, constantCoeff (φ' i) = 0)
    {n : ℕ} (h : ∀ i, Eqn n (φ' i) (φ i)) (i : ι) : Eqn n (Err hl S φ' i) (Err hl S φ i) :=
  (Eqn.subst_left (hs_el (mi0 hl φ' h0') h0') (hs_el (mi0 hl φ h0) h0) (by rintro (s | s); exacts [(h s).rescale _, h s]) _).add
    (Eqn.subst_left (hs_el h0' (pl0 hl φ' h0')) (hs_el h0 (pl0 hl φ h0)) (by rintro (s | s); exacts [h s, (h s).rescale _]) _)

/-- loss of radius per step, in units of δ -/
noncomputable def kap (p : Par ι) : ℝ := 11 + p.T + Fintype.card ι
noncomputable def ff (p : Par ι) (δ : ℝ) : ℝ≥0∞ := f2 p δ + f3 p δ * f2 p δ + f3 p δ * f2 p δ ^ 2 + f4 p δ * (f3 p δ * f2 p δ)
theorem ff_big [Nonempty ι] (p : Par ι) : Big (ff p) := by
  have a := f2_big (p := p)
  have b := f3_big p
  have c := f4_big p
  exact ((a.add (b.mul a)).add (b.mul (a.pow 2))).add (c.mul (b.mul a))

/-- **Full step** (proposition of §3 of the paper proof). -/
theorem full_step [Nonempty ι] {p : Par ι} {ρ : ℝ} {a ϵ : ℝ≥0∞} {F : Ser ι} {φ : ι → Ser (ι ⊕ ι)} (G : Good p ρ a F φ) (ρ1 : ρ ≤ 1) {δ : ℝ} (d0 : 0 < δ) (dr : kap p * δ < ρ)
    (hE : ∀ i, nc (Wb ρ) (Err p.lz (SF F) φ i) ≤ ϵ) (o3 : ∀ i, Eqn 3 (Err p.lz (SF F) φ i) 0) (hs : a + ff p δ * ϵ ≤ p.a0) (hs1 : ff p δ * ϵ ≤ 1) :
    ∃ (F' : Ser ι) (φ' : ι → Ser (ι ⊕ ι)), Good p (ρ - kap p * δ) (a + ff p δ * ϵ) F' φ' ∧
      (∀ i, nc (Wb (ρ - kap p * δ)) (Err p.lz (SF F') φ' i) ≤ ff p δ * ϵ ^ 2) ∧
      (∀ i, nc (Wb (ρ - kap p * δ)) (φ' i - φ i) ≤ ff p δ * ϵ) ∧
      nc (Wn (ρ - kap p * δ)) (subst (vv p.mz φ) (F' - F)) ≤ ff p δ * ϵ ∧
      ∀ n, (∀ i, Eqn n (Err p.lz (SF F) φ i) 0) → Eqn (n + 1) F' F ∧ (∀ i, Eqn n (φ' i) (φ i)) ∧ ∀ i, Eqn n (Err p.lz (SF F') φ' i) 0 := by
  have T0 : 0 ≤ p.T * δ := by positivity
  have N0 : 0 ≤ Fintype.card ι * δ := by positivity
  have ek : kap p * δ = 11 * δ + p.T * δ + Fintype.card ι * δ := by rw [kap]; ring
  rw [ek] at dr
  have e1 : (3 + p.T) * δ = 3 * δ + p.T * δ := by ring
  have e2 : (5 + Fintype.card ι) * δ = 5 * δ + Fintype.card ι * δ := by ring
  have g2 : f2 p δ * ϵ + f4 p δ * (f3 p δ * (f2 p δ * ϵ)) ≤ ff p δ * ϵ := by
    calc _ = (f2 p δ + f4 p δ * (f3 p δ * f2 p δ)) * ϵ := by ring
      _ ≤ _ := mul_le_mul' (by unfold ff; exact add_le_add (by rw [add_assoc]; exact le_self_add) le_rfl) le_rfl
  have g3 : f3 p δ * (f2 p δ * ϵ) ≤ ff p δ * ϵ := by
    rw [← mul_assoc]; exact mul_le_mul' (by unfold ff; exact le_add_right (le_add_right le_add_self)) le_rfl
  have g4 : f3 p δ * (f2 p δ * ϵ) ^ 2 ≤ ff p δ * ϵ ^ 2 := by
    rw [mul_pow, ← mul_assoc]; exact mul_le_mul' (by unfold ff; exact le_add_right le_add_self) le_rfl
  have hs' : a + f2 p δ * ϵ + f4 p δ * (f3 p δ * (f2 p δ * ϵ)) ≤ a + ff p δ * ϵ := by rw [add_assoc]; exact add_le_add le_rfl g2
  obtain ⟨F', G1, E1, O1, av, Fd⟩ := table_good G ρ1 d0 (by linarith) hE o3 (le_self_add.trans (hs'.trans hs))
  obtain ⟨u, su, ub, uo, E2⟩ := conj_good G1 (by linarith) (le_self_add.trans (hs'.trans hs)) d0 (by rw [e1]; linarith) E1 av (g3.trans hs1)
  have u3 := uo 3 (O1 3 o3).2
  have u0 : ∀ i, constantCoeff (u i) = 0 := fun i => by rw [(u3 i).const, map_zero]
  rw [e1] at ub E2
  have G2 := G1.mono (ρ' := ρ - 3 * δ - (3 * δ + p.T * δ)) (by linarith) (by linarith) le_rfl
  have G3 := persist G2 (by linarith) d0 (by rw [e2]; linarith) su ub u3 (hs'.trans hs) (le_add_self.trans (g2.trans hs1))
  have eR : ρ - 3 * δ - (3 * δ + p.T * δ) - (5 + Fintype.card ι) * δ = ρ - kap p * δ := by rw [e2, ek]; ring
  have R0 : 0 ≤ ρ - kap p * δ := by rw [ek]; linarith
  have R1 : ρ - kap p * δ ≤ ρ - 3 * δ - (3 * δ + p.T * δ) := by rw [ek]; linarith
  rw [eR] at G3
  refine ⟨F', φ + u, G3.mono R0 le_rfl hs', fun i => (Wb_mono R0 R1 _).trans ((E2 u0 i).trans g4), fun i => ?_, ?_, fun n hn => ⟨(O1 n hn).1, fun i => ?_, fun i => ?_⟩⟩
  · rw [Pi.add_apply, add_sub_cancel_left]; exact (Wb_mono R0 R1 _).trans ((ub i).trans g3)
  · exact (Wn_mono R0 (by linarith) _).trans (Fd.trans (le_self_add.trans g2))
  · have := (Eqn.refl n (φ i)).add (uo n (O1 n hn).2 i); rwa [add_zero] at this
  · exact (Eqn.Err p.lz (SF F') G.h0 G3.h0 (fun i => by have := (Eqn.refl n (φ i)).add (uo n (O1 n hn).2 i); rwa [add_zero] at this) i).trans ((O1 n hn).2 i)
end Treschev.N
#print axioms Treschev.N.full_step
#print axioms Treschev.N.ff_big
