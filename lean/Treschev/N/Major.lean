import Mathlib
/-! # n dimensions: geometric majorants -/
open Finset
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [DecidableEq ι]
open MvPowerSeries

/-- coefficients of 1/(1-D) -/
noncomputable def geo (D : MvPowerSeries ι ℝ≥0∞) (K : ι →₀ ℕ) : ℝ≥0∞ := ∑' m : ℕ, coeff K (D ^ m)

theorem geo_step (D : MvPowerSeries ι ℝ≥0∞) (K : ι →₀ ℕ) :
    ∑ p ∈ antidiagonal K, coeff p.1 D * geo D p.2 ≤ geo D K := by
  simp only [geo, ← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  calc _ = ∑' m : ℕ, coeff K (D ^ (m + 1)) := tsum_congr fun m => by rw [pow_succ', coeff_mul]
    _ ≤ _ := tsum_comp_le_tsum_of_injective (add_left_injective 1) (fun m : ℕ => coeff K (D ^ m))

theorem one_le_geo (D : MvPowerSeries ι ℝ≥0∞) (K : ι →₀ ℕ) : coeff K (1 : MvPowerSeries ι ℝ≥0∞) ≤ geo D K := by
  have := ENNReal.le_tsum (f := fun m : ℕ => coeff K (D ^ m)) 0
  rw [geo]; simpa using this

/-- weighted sum of coefficients -/
noncomputable def Nw (P : (ι →₀ ℕ) → ℝ≥0∞) (F : MvPowerSeries ι ℝ≥0∞) : ℝ≥0∞ := ∑' K, coeff K F * P K

theorem tsum_antidiagonal (f : (ι →₀ ℕ) × (ι →₀ ℕ) → ℝ≥0∞) :
    ∑' K, ∑ p ∈ antidiagonal K, f p = ∑' p, f p := by
  rw [← (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ι →₀ ℕ)).tsum_eq f]
  have h3 := ENNReal.tsum_sigma (β := fun N : ι →₀ ℕ => {x // x ∈ antidiagonal N}) (fun (_ : ι →₀ ℕ) p => f p.1)
  refine Eq.trans ?_ h3.symm
  refine tsum_congr fun N => ?_
  rw [tsum_fintype]
  exact (Finset.sum_coe_sort (antidiagonal N) f).symm

theorem Nw_mul {P : (ι →₀ ℕ) → ℝ≥0∞} (hP : ∀ a b, P (a + b) ≤ P a * P b) (F G : MvPowerSeries ι ℝ≥0∞) :
    Nw P (F * G) ≤ Nw P F * Nw P G := by
  unfold Nw
  calc _ ≤ ∑' K, ∑ p ∈ antidiagonal K, (coeff p.1 F * P p.1) * (coeff p.2 G * P p.2) := by
        refine ENNReal.tsum_le_tsum fun K => ?_
        rw [coeff_mul, sum_mul]
        refine sum_le_sum fun p hp => ?_
        rw [← mem_antidiagonal.mp hp]
        calc _ ≤ coeff p.1 F * coeff p.2 G * (P p.1 * P p.2) := by gcongr; exact hP _ _
          _ = _ := by ring
    _ = _ := by
        rw [tsum_antidiagonal (fun p => (coeff p.1 F * P p.1) * (coeff p.2 G * P p.2)), ENNReal.tsum_prod']
        simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

theorem Nw_pow {P : (ι →₀ ℕ) → ℝ≥0∞} (hP : ∀ a b, P (a + b) ≤ P a * P b) (D : MvPowerSeries ι ℝ≥0∞) (m : ℕ) :
    Nw P (D ^ (m + 1)) ≤ Nw P D ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ D, pow_succ (Nw P D)]; exact (Nw_mul hP _ _).trans (by gcongr)

/-- everything except the constant term of 1/(1-D) is small when D is -/
theorem geo_tail {P : (ι →₀ ℕ) → ℝ≥0∞} (hP : ∀ a b, P (a + b) ≤ P a * P b) (D : MvPowerSeries ι ℝ≥0∞) :
    ∑' K, (if K = 0 then 0 else geo D K * P K) ≤ Nw P D * (1 - Nw P D)⁻¹ := by
  calc _ ≤ ∑' K, ∑' m : ℕ, coeff K (D ^ (m + 1)) * P K := by
        refine ENNReal.tsum_le_tsum fun K => ?_
        split_ifs with h
        · exact zero_le
        · rw [geo, tsum_eq_zero_add' ENNReal.summable, ENNReal.tsum_mul_right]
          simp [coeff_one, h]
    _ = ∑' m : ℕ, Nw P (D ^ (m + 1)) := ENNReal.tsum_comm
    _ ≤ ∑' m : ℕ, Nw P D * Nw P D ^ m := ENNReal.tsum_le_tsum fun m => (Nw_pow hP D m).trans_eq (pow_succ' _ _)
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- A is dominated: |A_K| Q_K ≤ c g_K -/
def Dom (Q g : (ι →₀ ℕ) → ℝ≥0∞) (A : MvPowerSeries ι ℂ) (c : ℝ≥0∞) : Prop := ∀ K, ‖coeff K A‖ₑ * Q K ≤ c * g K

theorem dom_step {Q : (ι →₀ ℕ) → ℝ≥0∞} (hQ : ∀ a b, Q (a + b) = Q a * Q b) {D : MvPowerSeries ι ℝ≥0∞}
    {A X : MvPowerSeries ι ℂ} {c a t : ℝ≥0∞} (hA : Dom Q (geo D) A c)
    (hX : ∀ K, ‖coeff K X‖ₑ * Q K ≤ (if K = 0 then a else 0) + t * coeff K D) :
    Dom Q (geo D) (X * A) ((a + t) * c) := fun K => by
  rw [coeff_mul]
  calc _ ≤ (∑ p ∈ antidiagonal K, ‖coeff p.1 X‖ₑ * ‖coeff p.2 A‖ₑ) * Q K := by
        gcongr; exact (enorm_sum_le _ _).trans (sum_le_sum fun p _ => (enorm_mul _ _).le)
    _ = ∑ p ∈ antidiagonal K, (‖coeff p.1 X‖ₑ * Q p.1) * (‖coeff p.2 A‖ₑ * Q p.2) := by
        rw [sum_mul]; refine sum_congr rfl fun p hp => ?_
        rw [← mem_antidiagonal.mp hp, hQ]; ring
    _ ≤ ∑ p ∈ antidiagonal K, ((if p.1 = 0 then a else 0) + t * coeff p.1 D) * (c * geo D p.2) :=
        sum_le_sum fun p _ => mul_le_mul' (hX _) (hA _)
    _ = ∑ p ∈ antidiagonal K, (if p.1 = 0 then a else 0) * (c * geo D p.2) + t * c * ∑ p ∈ antidiagonal K, coeff p.1 D * geo D p.2 := by
        rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun p _ => by ring
    _ ≤ a * (c * geo D K) + t * c * geo D K := by
        refine add_le_add (le_of_eq ?_) (by gcongr; exact geo_step D K)
        rw [sum_eq_single (0, K)]
        · simp
        · rintro ⟨x, y⟩ h1 h2
          have : x ≠ 0 := fun h => h2 (by subst h; simpa using mem_antidiagonal.mp h1)
          simp [this]
        · simp
    _ = _ := by ring

theorem dom_one {Q : (ι →₀ ℕ) → ℝ≥0∞} (h0 : Q 0 = 1) (D : MvPowerSeries ι ℝ≥0∞) : Dom Q (geo D) 1 1 := fun K => by
  rw [one_mul]; refine le_trans ?_ (one_le_geo D K)
  by_cases h : K = 0
  · simp [h, h0]
  · simp [coeff_one, h]

theorem dom_pow {Q : (ι →₀ ℕ) → ℝ≥0∞} (hQ : ∀ a b, Q (a + b) = Q a * Q b) {D : MvPowerSeries ι ℝ≥0∞}
    {A X : MvPowerSeries ι ℂ} {c a t : ℝ≥0∞} (hA : Dom Q (geo D) A c)
    (hX : ∀ K, ‖coeff K X‖ₑ * Q K ≤ (if K = 0 then a else 0) + t * coeff K D) (n : ℕ) :
    Dom Q (geo D) (X ^ n * A) ((a + t) ^ n * c) := by
  induction n with
  | zero => simpa using hA
  | succ n ih => rw [pow_succ', mul_assoc, pow_succ', mul_assoc]; exact dom_step hQ ih hX

theorem dom_prod {Q : (ι →₀ ℕ) → ℝ≥0∞} (hQ : ∀ a b, Q (a + b) = Q a * Q b) {D : MvPowerSeries ι ℝ≥0∞}
    {A : MvPowerSeries ι ℂ} {X : ι → MvPowerSeries ι ℂ} {c : ℝ≥0∞} {a t : ι → ℝ≥0∞} (hA : Dom Q (geo D) A c)
    (hX : ∀ l K, ‖coeff K (X l)‖ₑ * Q K ≤ (if K = 0 then a l else 0) + t l * coeff K D) (n : ι → ℕ) (S : Finset ι) :
    Dom Q (geo D) ((∏ l ∈ S, X l ^ n l) * A) ((∏ l ∈ S, (a l + t l) ^ n l) * c) := by
  induction S using Finset.induction_on with
  | empty => simpa using hA
  | insert l S h ih => rw [prod_insert h, prod_insert h, mul_assoc, mul_assoc]; exact dom_pow hQ ih (hX l) _
end Treschev.N
