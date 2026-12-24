import Treschev.N.Conv
/-! # n dimensions: the constants of the scheme for given multipliers -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section
variable (mu : ι → ℂ)
abbrev la (i : ι) : ℂ := mu i * mu i
noncomputable def fq (i : ι) : ℂ := 2 / (mu i + (mu i)⁻¹) ^ 2
def dZ : Matrix ι (ι ⊕ ι) ℂ := fun i b => if b.elim id id = i then 1 else 0
noncomputable def dV : Matrix ι ι ℂ := Matrix.diagonal fun i => mu i + (mu i)⁻¹
noncomputable def dO : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fun a b => if a.elim id id = b.elim id id then fq mu (a.elim id id) * (lamv (la mu) b - lamv (la mu) a) else 0
noncomputable def dOi : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fun a b => if a = b.swap then (dO mu b a)⁻¹ else 0
variable {mu} (mn : ∀ i, ‖mu i‖ = 1) {g : ℝ} (g0 : 0 ≤ g) {T : ℕ} (hd : Dio (la mu) g T)
include mn
omit [Fintype ι] [DecidableEq ι] in
theorem mu_ne (i) : mu i ≠ 0 := fun h => by have := mn i; rw [h, norm_zero] at this; norm_num at this
omit [Fintype ι] [DecidableEq ι] in
theorem la_ne (i) : la mu i ≠ 0 := mul_ne_zero (mu_ne mn i) (mu_ne mn i)
include g0 hd
theorem la_sq (i) : la mu i * la mu i ≠ 1 := fun h => by
  have hl := la_ne mn
  refine dio_ne g0 hd (s := chi (Sum.inl i) + chi (Sum.inl i)) (fun e => ?_) ?_
  · have := congrFun e i; simp [chi] at this
  · rw [pw_add hl, pw_chi hl]; exact h
theorem la_neg (i) : la mu i ≠ -1 := fun h => la_sq mn g0 hd i (by rw [h]; norm_num)
theorem mu_add (i) : mu i + (mu i)⁻¹ ≠ 0 := fun h => by
  have m0 := mu_ne mn i
  field_simp at h
  exact la_neg mn g0 hd i (by rw [la]; linear_combination h)
theorem fq_eq (i) : fq mu i * (la mu i + (la mu i)⁻¹ + 2) = 2 := by
  have m0 := mu_ne mn i
  have h := mu_add mn g0 hd i
  have : la mu i + (la mu i)⁻¹ + 2 = (mu i + (mu i)⁻¹) ^ 2 := by rw [la]; field_simp; ring
  rw [this, fq, div_mul_cancel₀ _ (pow_ne_zero 2 h)]
theorem fq_ne (i) : fq mu i ≠ 0 := div_ne_zero two_ne_zero (pow_ne_zero 2 (mu_add mn g0 hd i))
theorem dO_ne (a : ι ⊕ ι) : dO mu a a.swap ≠ 0 := by
  have k : ∀ i, (la mu i)⁻¹ - la mu i ≠ 0 := fun i h => la_sq mn g0 hd i (by
    have l0 := la_ne mn i
    rw [sub_eq_zero] at h
    calc la mu i * la mu i = la mu i * (la mu i)⁻¹ := by rw [h]
      _ = 1 := mul_inv_cancel₀ l0)
  rcases a with i | i
  · simp only [dO, Sum.swap_inl, Sum.elim_inl, Sum.elim_inr, id, ite_true, lamv]; exact mul_ne_zero (fq_ne mn g0 hd i) (k i)
  · simp only [dO, Sum.swap_inr, Sum.elim_inl, Sum.elim_inr, id, ite_true, lamv]
    exact mul_ne_zero (fq_ne mn g0 hd i) (by rw [← neg_sub]; exact neg_ne_zero.mpr (k i))
omit mn g0 hd in
theorem dO_zero (a b : ι ⊕ ι) (h : b ≠ a.swap) : dO mu a b = 0 := by
  rw [dO]; split_ifs with e
  · have : a = b := by rcases a with i | i <;> rcases b with j | j <;> simp_all
    rw [this, sub_self, mul_zero]
  · rfl
/-- **The constants for given μ.** -/
noncomputable def mkPar : Par ι where
  mu := mu
  mn := mn
  g := g
  g0 := g0
  T := T
  hd := hd
  Z0 := dZ
  V0 := dV mu
  Vi := Matrix.diagonal fun i => (mu i + (mu i)⁻¹)⁻¹
  hV := by
    rw [dV, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1
    funext i; exact mul_inv_cancel₀ (mu_add mn g0 hd i)
  H0 := Matrix.diagonal (fq mu)
  Hi := Matrix.diagonal fun i => (fq mu i)⁻¹
  hH := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1
    funext i; exact mul_inv_cancel₀ (fq_ne mn g0 hd i)
  O0 := dO mu
  Oi := dOi mu
  hO := by
    ext a b
    rw [Matrix.mul_apply, sum_eq_single a.swap (fun c _ hc => by rw [dO_zero a c hc, zero_mul]) (fun h => absurd (mem_univ _) h), dOi, Matrix.one_apply]
    by_cases h : a = b
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, mul_inv_cancel₀ (dO_ne mn g0 hd a)]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]; exact fun e => h (Sum.swap_injective e)
  Oe := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, dZ, dO, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
    by_cases h : a.elim id id = b.elim id id
    · simp only [h, ite_true]; ring
    · simp [h, Ne.symm h]
  Oa a b h := by
    refine dO_zero a b fun e => h ?_
    rw [e]; rcases a with i | i <;> simp [chi]
  F0 := 1
end
end Treschev.N
#print axioms Treschev.N.mkPar
