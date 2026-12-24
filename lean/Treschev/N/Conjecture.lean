import Mathlib

/-! # Treschev's conjecture in his own setting

D. Treschev, *A locally integrable multi-dimensional billiard system*, Conjecture 1 (arXiv:1612.00187).
This file contains the STATEMENT, `TreschevConjecture`, together with proved sanity checks of the definitions.
The proof is `Treschev.N.treschev_conjecture` in `Final.lean`. It depends on Mathlib only, so that the statement can be read without the rest of the project.

The boundary in ℝⁿ × ℝ is given near the two-periodic orbit by the graphs of f and -f, f(0) < 0. Impact points project to
a, b, c ∈ ℝⁿ, and the length of the chord is L(a,b) = √(|a-b|² + (f(a)+f(b))²). The points are consecutive iff
∂_b (L(a,b) + L(b,c)) = 0. The conjugacy is (χ(λ⁻¹z), χ(z)), with z̄ written as an independent variable:
`Sum.inl i` stands for z_i and `Sum.inr i` for z̄_i. -/
open MvPowerSeries
namespace Treschev.Conj

variable {ι : Type*} [Fintype ι]

/-- F ∘ ρ, where ρ(z, z̄) = (λz, λ⁻¹z̄); note λ̄ = λ⁻¹ -/
noncomputable def rot (lam : ι → ℂ) : MvPowerSeries (ι ⊕ ι) ℂ →+* MvPowerSeries (ι ⊕ ι) ℂ :=
  rescale (Sum.elim lam lam⁻¹)

/-- L(x,y)² = |x-y|² + (f(x)+f(y))² for series x, y -/
noncomputable def chordSq (f : MvPowerSeries ι ℝ) (x y : ι → MvPowerSeries (ι ⊕ ι) ℂ) : MvPowerSeries (ι ⊕ ι) ℂ :=
  ∑ j, (x j - y j) ^ 2 + (subst x f + subst y f) ^ 2

/-- L(x,y) ∂L(x,y)/∂x_j = x_j - y_j + ∂_jf(x) (f(x)+f(y)), see `hasDerivAt_chord` -/
noncomputable def force (f : MvPowerSeries ι ℝ) (x y : ι → MvPowerSeries (ι ⊕ ι) ℂ) (j : ι) : MvPowerSeries (ι ⊕ ι) ℂ :=
  x j - y j + subst x (pderiv (R := ℝ) j f) * (subst x f + subst y f)

/-- A formal solution (f, χ) with f(0) = f₀ and linear part χ_j = a_j (z_j + z̄_j) + ⋯; these are Treschev's conditions (1)-(4) in
the normalization of his Theorem 1. The normalization matters: without it the λ_j could be permuted, and f would not be unique. -/
structure IsFormalSolution (lam : ι → ℂ) (f₀ : ℝ) (a : ι → ℝ) (f : MvPowerSeries ι ℝ)
    (χ : ι → MvPowerSeries (ι ⊕ ι) ℂ) : Prop where
  /-- f is even in every variable -/
  even : ∀ N : ι →₀ ℕ, (∃ i, Odd (N i)) → coeff N f = 0
  value : constantCoeff f = f₀
  /-- χ is odd -/
  odd : ∀ (j : ι) (N : ι ⊕ ι →₀ ℕ), Even N.degree → coeff N (χ j) = 0
  /-- χ is real: the coefficients of z^s z̄^t and z^t z̄^s are conjugate -/
  real : ∀ (j : ι) (N : ι ⊕ ι →₀ ℕ), coeff (N.mapDomain Sum.swap) (χ j) = starRingEnd ℂ (coeff N (χ j))
  linear_same : ∀ j, coeff (Finsupp.single (Sum.inl j) 1) (χ j) = a j
  linear_other : ∀ j i, i ≠ j → coeff (Finsupp.single (Sum.inl i) 1) (χ j) = 0
  /-- ∂₂L(χ∘ρ⁻¹, χ) + ∂₁L(χ, χ∘ρ) = 0, multiplied by both lengths. Here l = L(χ, χ∘ρ), the root with l(0) = -2f₀ > 0,
  and L(χ∘ρ⁻¹, χ) = l∘ρ⁻¹. -/
  conjugacy : ∃ l : MvPowerSeries (ι ⊕ ι) ℂ,
    l ^ 2 = chordSq f χ (fun i => rot lam (χ i)) ∧ constantCoeff l = ((-2 * f₀ : ℝ) : ℂ) ∧
    ∀ j, force f χ (fun i => rot lam⁻¹ (χ i)) j * l + force f χ (fun i => rot lam (χ i)) j * rot lam⁻¹ l = 0

/-- Convergence near the origin: Σ |F_N| r^{|N|} < ∞ for some r > 0 -/
def IsConvergent {σ 𝕜 : Type*} [NormedField 𝕜] (F : MvPowerSeries σ 𝕜) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Summable fun N : σ →₀ ℕ => ‖coeff N F‖ * r ^ N.degree

/-- |λ^s - 1| ≥ γ |s|^{-τ} for all s ∈ ℤⁿ \ {0}, where |s| = Σ|s_i| -/
def IsDiophantine (lam : ι → ℂ) : Prop :=
  ∃ γ τ : ℝ, 0 < γ ∧ ∀ s : ι → ℤ, s ≠ 0 → γ * (∑ i, |(s i : ℝ)|) ^ (-τ) ≤ ‖∏ i, lam i ^ s i - 1‖

/-- **Treschev's Conjecture 1**, any dimension. For Diophantine λ on the unit torus and f₀ < 0 there is a convergent f such that
(1) for all a_j > 0 there is a convergent χ solving the conjugacy equation with this f;
(2) every formal solution, convergent or not, has this f. So "the series presenting f" is this one.
χ is not unique (gauge symmetry), and a divergent gauge gives a divergent χ, so for χ one can only claim that a convergent choice exists. -/
def TreschevConjecture : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℂ), 0 < n → (∀ i, ‖lam i‖ = 1) → IsDiophantine lam → ∀ f₀ : ℝ, f₀ < 0 →
    ∃ f : MvPowerSeries (Fin n) ℝ, IsConvergent f ∧
      (∀ a : Fin n → ℝ, (∀ j, 0 < a j) → ∃ χ, IsFormalSolution lam f₀ a f χ ∧ ∀ j, IsConvergent (χ j)) ∧
      ∀ (a : Fin n → ℝ) (f' : MvPowerSeries (Fin n) ℝ) (χ' : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ),
        (∀ j, 0 < a j) → IsFormalSolution lam f₀ a f' χ' → f' = f

/-! ### Sanity checks -/

/-- The length l in `conjugacy` is determined by its square and its constant term. -/
theorem chord_unique {σ : Type*} {l l' : MvPowerSeries σ ℂ} {c : ℂ} (c0 : c ≠ 0) (h : l ^ 2 = l' ^ 2)
    (hl : constantCoeff l = c) (hl' : constantCoeff l' = c) : l = l' := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact h
  · exfalso
    have := congrArg constantCoeff h
    rw [map_neg, hl, hl'] at this
    exact c0 (self_eq_neg.mp this)

/-- `force` is L ∂L/∂x_j for the actual length of the chord between (x, f(x)) and (y, -f(y)). -/
theorem hasDerivAt_chord [DecidableEq ι] (f : (ι → ℝ) → ℝ) (x y : ι → ℝ) (j : ι) (f' : ℝ)
    (hf : HasDerivAt (fun t => f (Function.update x j t)) f' (x j))
    (h : 0 < ∑ i, (x i - y i) ^ 2 + (f x + f y) ^ 2) :
    HasDerivAt (fun t => √(∑ i, (Function.update x j t i - y i) ^ 2 + (f (Function.update x j t) + f y) ^ 2))
      ((x j - y j + f' * (f x + f y)) / √(∑ i, (x i - y i) ^ 2 + (f x + f y) ^ 2)) (x j) := by
  have e : Function.update x j (x j) = x := Function.update_eq_self j x
  have s : HasDerivAt (fun t => ∑ i, (Function.update x j t i - y i) ^ 2) (2 * (x j - y j)) (x j) := by
    have : ∀ i ∈ Finset.univ, HasDerivAt (fun t => (Function.update x j t i - y i) ^ 2)
        (if i = j then 2 * (x j - y j) else 0) (x j) := fun i _ => by
      by_cases hi : i = j
      · subst hi
        have := ((hasDerivAt_id (x i)).sub_const (y i)).fun_pow 2
        simpa using this
      · simpa [hi, Function.update_of_ne hi] using hasDerivAt_const (x j) ((x i - y i) ^ 2)
    simpa using HasDerivAt.fun_sum this
  have g := (s.add ((hf.add_const (f y)).pow 2)).sqrt (by simpa [e] using h.ne')
  convert g using 1
  simp only [Pi.add_apply, Pi.pow_apply, e]
  have : √(∑ i, (x i - y i) ^ 2 + (f x + f y) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  field_simp
  push_cast
  ring

end Treschev.Conj
