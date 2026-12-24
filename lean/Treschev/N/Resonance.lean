import Treschev.N.NewtonAlg
/-! # n dimensions: the resonant obstruction is quadratically small (algebraic part)

Series are graded by the torus weight wt (z^j w^k ↦ j - k). χ a is the weight of the variable number a.
Vectors are resonant in weight χ a, covectors in weight -χ a, invariant 2-forms have weight -(χ a + χ b). -/
open Matrix MvPowerSeries Finset
namespace Treschev.N
variable {α : Type*} {G : Type*} [AddCommGroup G] [DecidableEq G] (wt : (α →₀ ℕ) →+ G)

/-- the part of weight g -/
noncomputable def pr (g : G) (F : MvPowerSeries α ℂ) : MvPowerSeries α ℂ := fun p => if wt p = g then coeff p F else 0
theorem coeff_pr (g : G) (F : MvPowerSeries α ℂ) (p) : coeff p (pr wt g F) = if wt p = g then coeff p F else 0 := rfl
theorem pr_add (g : G) (F H : MvPowerSeries α ℂ) : pr wt g (F + H) = pr wt g F + pr wt g H := by
  ext p; simp only [coeff_pr, map_add]; split_ifs <;> simp
theorem pr_zero (g : G) : pr wt g 0 = 0 := by ext p; simp [coeff_pr]
theorem pr_pr (g : G) (F : MvPowerSeries α ℂ) : pr wt g (pr wt g F) = pr wt g F := by
  ext p; simp only [coeff_pr]; split_ifs <;> rfl
theorem pr_sum {β : Type*} (g : G) (s : Finset β) (F : β → MvPowerSeries α ℂ) : pr wt g (∑ i ∈ s, F i) = ∑ i ∈ s, pr wt g (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pr_zero]
  | insert a s h ih => rw [sum_insert h, sum_insert h, pr_add, ih]

/-- multiplication by a homogeneous series shifts the weight -/
theorem pr_mul {a b c : G} (hc : c = a + b) {N : MvPowerSeries α ℂ} (hN : pr wt a N = N) (F : MvPowerSeries α ℂ) :
    pr wt c (N * F) = N * pr wt b F := by
  classical
  ext p
  rw [coeff_pr, coeff_mul, coeff_mul]
  have n0 : ∀ q, wt q ≠ a → coeff q N = 0 := fun q hq => by rw [← hN, coeff_pr, ite_eq_right hq]
  have : ∀ q ∈ antidiagonal p, coeff q.1 N * coeff q.2 (pr wt b F) = if wt p = c then coeff q.1 N * coeff q.2 F else 0 := fun q hq => by
    have e : wt p = wt q.1 + wt q.2 := by rw [← map_add, HasAntidiagonal.mem_antidiagonal.mp hq]
    by_cases h : wt q.1 = a
    · rw [coeff_pr]
      have : wt p = c ↔ wt q.2 = b := by rw [e, hc, h]; exact add_right_inj a
      simp only [this]; split_ifs <;> simp
    · rw [n0 _ h]; simp
  rw [sum_congr rfl this]; split_ifs <;> simp

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (χ : κ → G)
/-- the torus average of a 2-form -/
noncomputable def avg (Om : Matrix κ κ (MvPowerSeries α ℂ)) : Matrix κ κ (MvPowerSeries α ℂ) :=
  fun a b => pr wt (-(χ a + χ b)) (Om a b)

/-- the inverse of an invariant form is an invariant bivector -/
theorem inv_invariant {Om W : Matrix κ κ (MvPowerSeries α ℂ)} (l : W * avg wt χ Om = 1) (r : avg wt χ Om * W = 1) (a b : κ) :
    pr wt (χ a + χ b) (W a b) = W a b := by
  let W' : Matrix κ κ (MvPowerSeries α ℂ) := fun a b => pr wt (χ a + χ b) (W a b)
  have one : avg wt χ Om * W' = 1 := by
    refine Matrix.ext fun a b => ?_
    have h := congrArg (fun M : Matrix κ κ (MvPowerSeries α ℂ) => pr wt (χ b - χ a) (M a b)) r
    simp only [Matrix.mul_apply, pr_sum] at h
    rw [Matrix.mul_apply]
    calc _ = ∑ j, pr wt (χ b - χ a) (avg wt χ Om a j * W j b) := sum_congr rfl fun j _ =>
          (pr_mul wt (a := -(χ a + χ j)) (b := χ j + χ b) (by abel) (pr_pr wt _ _) _).symm
      _ = _ := h
      _ = _ := by
          rw [Matrix.one_apply]; split_ifs with hab
          · subst hab; classical
            ext p; rw [coeff_pr, sub_self, coeff_one]
            by_cases hp : p = 0
            · simp [hp]
            · simp [hp]
          · exact pr_zero wt _
  have : W' = W := by rw [← Matrix.one_mul W', ← l, Matrix.mul_assoc, one, Matrix.mul_one]
  exact congrFun (congrFun this a) b

/-- **The obstruction.** If the covector g has no resonant part, the resonant part of ω⁻¹g only sees ω - ⟨ω⟩. -/
theorem obstruction_quadratic {Om W Wb : Matrix κ κ (MvPowerSeries α ℂ)} (wl : W * Om = 1)
    (l : Wb * avg wt χ Om = 1) (r : avg wt χ Om * Wb = 1) {c : Type*} (g : Matrix κ c (MvPowerSeries α ℂ))
    (hg : ∀ a i, pr wt (-χ a) (g a i) = 0) (a : κ) (i : c) :
    pr wt (χ a) ((W * g) a i) = pr wt (χ a) (-(W * (Om - avg wt χ Om) * Wb * g) a i) := by
  have z : pr wt (χ a) ((Wb * g) a i) = 0 := by
    rw [Matrix.mul_apply, pr_sum]
    refine sum_eq_zero fun b _ => ?_
    rw [pr_mul wt (a := χ a + χ b) (b := -χ b) (by abel) (inv_invariant wt χ l r a b), hg, mul_zero]
  have e : W * g = Wb * g + -(W * (Om - avg wt χ Om) * Wb * g) := by
    rw [Matrix.mul_sub, wl, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc W, r, Matrix.mul_one, Matrix.sub_mul]; abel
  rw [e, Matrix.add_apply, pr_add, z, zero_add]; rfl

/-- **ω - ⟨ω⟩ solves a small divisor equation** whose right side is the defect of invariance. -/
theorem om_divisor (σ : MvPowerSeries α ℂ ≃+* MvPowerSeries α ℂ) (ν : AddChar G ℂ)
    (hσ : ∀ F p, coeff p (σ.symm F) = ν (wt p) * coeff p F) (Om D : Matrix κ κ (MvPowerSeries α ℂ))
    (h : Om - (diagonal fun a => C (ν (χ a)))ᵀ * dn σ Om * (diagonal fun a => C (ν (χ a))) = D) (a b : κ) (p : α →₀ ℕ)
    (nr : wt p ≠ -(χ a + χ b) → ν (wt p + χ a + χ b) ≠ 1) :
    coeff p ((Om - avg wt χ Om) a b) = if wt p = -(χ a + χ b) then 0 else coeff p (D a b) / (1 - ν (wt p + χ a + χ b)) := by
  have e : coeff p (D a b) = (1 - ν (wt p + χ a + χ b)) * coeff p (Om a b) := by
    rw [← h, Matrix.sub_apply, diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul, map_sub, mul_comm _ (C (ν (χ b))),
      coeff_C_mul, coeff_C_mul]
    change _ - _ * (_ * coeff p (σ.symm (Om a b))) = _
    rw [hσ, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]; ring
  rw [Matrix.sub_apply, map_sub, avg, coeff_pr]
  split_ifs with hp
  · exact sub_self _
  · rw [e, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (nr hp).symm), sub_zero]
end Treschev.N
#print axioms Treschev.N.obstruction_quadratic
#print axioms Treschev.N.om_divisor
