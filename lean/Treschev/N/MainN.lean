import Treschev.N.IterN
import Treschev.N.Unique
/-! # n dimensions: the theorem on convergence -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Σ |F_N| r^{|N|} < ∞ for some r > 0: convergence near the origin -/
def Converges {β : Type*} (F : MvPowerSeries β ℂ) : Prop := ∃ r : ℝ, 0 < r ∧ Summable fun N : β →₀ ℕ => ‖coeff N F‖ * r ^ N.degree

theorem conv_of_cv {β : Type*} {F : Ser β} (h : Cv F) : Converges F := by
  obtain ⟨r, r0, hr⟩ := h
  refine ⟨r, r0, ?_⟩
  have := ENNReal.summable_toReal hr
  refine this.congr fun N => ?_
  rw [Pd, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal r0.le, toReal_enorm]
theorem Pd_Wn [Nonempty ι] {r : ℝ} (r0 : 0 < r) (N : ι →₀ ℕ) : Pd (r / Fintype.card ι) N ≤ Wn r N := by
  have n1 := n_pos (ι := ι)
  have := prod_le_W r0 (fun _ : ι => r / Fintype.card ι) (fun _ => by positivity) (by
    rw [sum_const, card_univ, nsmul_eq_mul, div_pow]
    calc _ = r ^ 2 * (1 / Fintype.card ι) := by field_simp
      _ ≤ r ^ 2 * 1 := by gcongr; rw [div_le_one (by linarith)]; exact n1
      _ = _ := mul_one _) N
  rw [prod_pow_eq_pow_sum] at this
  rw [Pd, Wn, ← ENNReal.ofReal_pow (by positivity), Finsupp.degree_eq_sum]; exact ENNReal.ofReal_le_ofReal this
theorem cv_Wn [Nonempty ι] {r : ℝ} (r0 : 0 < r) {F : Ser ι} (h : nc (Wn r) F ≠ ⊤) : Cv F :=
  ⟨r / Fintype.card ι, div_pos r0 (by have := n_pos (ι := ι); linarith), ne_top_of_le_ne_top h (nc_mono (Pd_Wn r0) F)⟩
theorem cv_Wb [Nonempty ι] {r : ℝ} (r0 : 0 < r) {F : Ser (ι ⊕ ι)} (h : nc (Wb r) F ≠ ⊤) : Cv F :=
  ⟨r / Fintype.card ι, div_pos r0 (by have := n_pos (ι := ι); linarith), ne_top_of_le_ne_top h (nc_mono (fun x => by
    refine le_trans (le_of_eq ?_) (Pd_Wn r0 _)
    rw [Pd, Pd, map_add]; congr 1
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sum_type]; rfl) F)⟩

/-- (F,φ) solves Treschev's problem with multipliers λ: F is even in every variable, F(0) = 1, φ_i = z_i + w_i + O_2 and
∂₂S(φ⁻,φ) + ∂₁S(φ,φ⁺) = 0 for S(y,y') = (g(y)+g(y')) F((y+y')/(g(y)+g(y'))), g(y) = √(1-|y|²), φ^±(z,w) = φ(λ^{±1}z,λ^{∓1}w). -/
structure Solution {lam : ι → ℂ} (hl : ∀ i, lam i ≠ 0) (F : Ser ι) (φ : ι → Ser (ι ⊕ ι)) : Prop where
  even : Sqr F
  one : constantCoeff F = 1
  lin : Nrm φ
  eq : ∀ i, Err hl (SF F) φ i = 0

theorem ne_of_norm {lam : ι → ℂ} (hn : ∀ i, ‖lam i‖ = 1) (i) : lam i ≠ 0 := fun h => by have := hn i; rw [h, norm_zero] at this; norm_num at this

/-- **Theorem (convergence of Treschev's billiard in dimension n+1).** Let |λ_i| = 1 and |λ^s - 1| ≥ γ |s|^{-τ} for all s ∈ ℤⁿ∖0.
Then there is exactly one formal series F for which the problem is solvable. It converges near 0 and has real coefficients,
and φ can be chosen convergent, symmetric in (z,w), odd in the pair (z_i,w_i) and even in the other pairs. -/
theorem treschev_n [Nonempty ι] {lam : ι → ℂ} (hn : ∀ i, ‖lam i‖ = 1) {γ τ : ℝ} (hγ : 0 < γ)
    (hd : ∀ s : ι → ℤ, s ≠ 0 → γ * (l1 s : ℝ) ^ (-τ) ≤ ‖∏ i, lam i ^ s i - 1‖) :
    ∃ F : Ser ι, Converges F ∧ (∀ N, (coeff N F).im = 0) ∧ (∃ φ, Solution (ne_of_norm hn) F φ ∧ Sm φ ∧ ∀ i, Converges (φ i)) ∧
      ∀ F' φ', Solution (ne_of_norm hn) F' φ' → F' = F := by
  choose mu hmu using fun i => IsAlgClosed.exists_pow_nat_eq (lam i) (n := 2) (by norm_num)
  have mn : ∀ i, ‖mu i‖ = 1 := fun i => by
    have := hn i; rw [← hmu, norm_pow] at this; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  obtain rfl : la mu = lam := funext fun i => by rw [← hmu, la, sq]
  set T := ⌈max τ 0⌉₊
  have g0 : 0 ≤ γ⁻¹ := (inv_pos.mpr hγ).le
  have D : Dio (la mu) γ⁻¹ T := fun s hs => by
    have l0 : 1 ≤ l1 s := by
      by_contra h
      have h0 : l1 s = 0 := by omega
      exact hs (funext fun i => by
        have := (sum_eq_zero_iff.mp h0) i (mem_univ i); simpa using this)
    have l1' : (1 : ℝ) ≤ l1 s := by exact_mod_cast l0
    have lp : (0 : ℝ) < l1 s := by linarith
    have a : (l1 s : ℝ) ^ τ ≤ (l1 s : ℝ) ^ T := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le l1' ((le_max_left _ _).trans (Nat.le_ceil _))
    have b := hd s hs
    calc (1 : ℝ) = γ⁻¹ * (l1 s : ℝ) ^ τ * (γ * (l1 s : ℝ) ^ (-τ)) := by
          rw [Real.rpow_neg lp.le]; have := (Real.rpow_pos_of_pos lp τ).ne'; field_simp
      _ ≤ γ⁻¹ * (l1 s : ℝ) ^ T * ‖pw (la mu) s - 1‖ := mul_le_mul (mul_le_mul_of_nonneg_left a g0) b (by positivity) (by positivity)
  obtain ⟨F, φ, r, r0, cF, cφ, hE, sq, sm, nm, one⟩ := exists_solution mn g0 D
  have nφ : Nrm φ := fun i => (nm i).mono (by norm_num)
  have hf := fq_eq mn g0 D
  have hm := la_neg mn g0 D
  exact ⟨F, conv_of_cv (cv_Wn r0 cF), F_real hn (la_ne mn) hf g0 D hm sq one nφ hE, ⟨φ, ⟨sq, one, nφ, hE⟩, sm, fun i => conv_of_cv (cv_Wb r0 (cφ i))⟩,
    fun F' φ' h => F_unique (la_ne mn) hf g0 D hm sq h.even one h.one nφ h.lin hE h.eq⟩
end Treschev.N
#print axioms Treschev.N.treschev_n
