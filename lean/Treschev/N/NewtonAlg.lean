import Mathlib
/-! # n dimensions: the algebra of the matrix Newton step

R is a ring of series, σ the rotation F ↦ F⁺. φ is a vector (index ι), Z = Dφ its matrix of derivatives with respect to
all variables (index κ = z's and w's), Λ = diag(λ, λ⁻¹) with inverse Λi, so that D(φ⁺) = Z⁺Λ and D(φ⁻) = Z⁻Λi.
h = ∂₁∂₂S(φ,φ⁺), B = the symmetric diagonal block. No Lagrangian condition is assumed anywhere. -/
open Matrix
namespace Treschev.N
variable {R : Type*} [CommRing R] (σ : R ≃+* R) {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- F⁺ -/
abbrev up {m n : Type*} (A : Matrix m n R) : Matrix m n R := A.map σ
/-- F⁻ -/
abbrev dn {m n : Type*} (A : Matrix m n R) : Matrix m n R := A.map σ.symm

theorem dn_mul {l m n : Type*} [Fintype m] (A : Matrix l m R) (B : Matrix m n R) : dn σ (A * B) = dn σ A * dn σ B := Matrix.map_mul
theorem dn_up {m n : Type*} (A : Matrix m n R) : dn σ (up σ A) = A := by ext; simp [dn, up]
theorem dn_sub {m n : Type*} (A B : Matrix m n R) : dn σ (A - B) = dn σ A - dn σ B := by ext; simp [dn]
theorem dn_add {m n : Type*} (A B : Matrix m n R) : dn σ (A + B) = dn σ A + dn σ B := by ext; simp [dn]
theorem dn_tr {m n : Type*} (A : Matrix m n R) : dn σ Aᵀ = (dn σ A)ᵀ := rfl

/-- the linearized operator u ↦ (h⁻)ᵀu⁻ + Bu + hu⁺; vectors are one-column matrices -/
def Lin (h B : Matrix ι ι R) {c : Type*} (u : Matrix ι c R) : Matrix ι c R := (dn σ h)ᵀ * dn σ u + B * u + h * up σ u

/-- the derivative of the error along all variables -/
def Der (h B : Matrix ι ι R) (Z : Matrix ι κ R) (Λ Λi : Matrix κ κ R) : Matrix ι κ R :=
  (dn σ h)ᵀ * (dn σ Z * Λi) + B * Z + h * (up σ Z * Λ)

/-- the pull-back of the symplectic form, dφ ∧ h dφ⁺ -/
def om (h : Matrix ι ι R) (Z : Matrix ι κ R) (Λ : Matrix κ κ R) : Matrix κ κ R :=
  Zᵀ * h * (up σ Z * Λ) - (up σ Z * Λ)ᵀ * hᵀ * Z

/-- **The form is invariant up to the derivative of the error.** -/
theorem om_invariant (h B : Matrix ι ι R) (Z : Matrix ι κ R) (Λ Λi : Matrix κ κ R) (hB : Bᵀ = B)
    (li : Λ * Λi = 1) (sL : dn σ Λ = Λ) (tL : Λiᵀ = Λi) :
    om σ h Z Λ - Λiᵀ * dn σ (om σ h Z Λ) * Λi = Zᵀ * Der σ h B Z Λ Λi - (Der σ h B Z Λ Λi)ᵀ * Z := by
  have li' : Λiᵀ * Λᵀ = 1 := by rw [← transpose_mul, li, transpose_one]
  have e : Λiᵀ * dn σ (om σ h Z Λ) * Λi = Λiᵀ * (dn σ Z)ᵀ * dn σ h * Z - Zᵀ * (dn σ h)ᵀ * (dn σ Z * Λi) := by
    rw [om, dn_sub, dn_mul, dn_mul, dn_mul, dn_mul, dn_mul, dn_tr, dn_tr, dn_tr, dn_mul, dn_up, sL, transpose_mul]
    calc _ = Λiᵀ * (dn σ Z)ᵀ * dn σ h * Z * (Λ * Λi) - (Λiᵀ * Λᵀ) * Zᵀ * (dn σ h)ᵀ * (dn σ Z * Λi) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = _ := by rw [li, li', Matrix.mul_one, Matrix.one_mul]
  rw [e, om, Der]
  simp only [Matrix.mul_add, Matrix.add_mul, transpose_add, transpose_mul, transpose_transpose, hB, Matrix.mul_assoc]
  abel

/-- **The step.** If V⁺ = ΛV + t - o with ZΛi t = 0, h Z⁺ t = -F, then u = ZV solves the linearized equation up to
(DE)V and terms with the obstruction o. -/
theorem newton_step (h B : Matrix ι ι R) (Z : Matrix ι κ R) (Λ Λi : Matrix κ κ R) (il : Λi * Λ = 1) (sLi : dn σ Λi = Λi)
    {c : Type*} (V t o : Matrix κ c R) (F : Matrix ι c R) (hV : up σ V = Λ * V + t - o)
    (t1 : Z * Λi * t = 0) (t2 : h * up σ Z * t = -F) :
    Lin σ h B (Z * V) = -F + Der σ h B Z Λ Λi * V + ((dn σ h)ᵀ * dn σ (Z * Λi * o) - h * up σ Z * o) := by
  have a : Z * V = Z * Λi * up σ V + Z * Λi * o := by
    rw [hV, Matrix.mul_sub, Matrix.mul_add, t1, Matrix.mul_assoc Z Λi, ← Matrix.mul_assoc Λi, il, Matrix.one_mul]; abel
  have b : dn σ (Z * V) = dn σ Z * Λi * V + dn σ (Z * Λi * o) := by
    have : dn σ (Z * V) = dn σ (Z * Λi * up σ V) + dn σ (Z * Λi * o) := by
      rw [← dn_add, ← a]
    rw [this, dn_mul σ (Z * Λi), dn_mul, dn_up, sLi]
  have d : h * up σ (Z * V) = h * (up σ Z * Λ) * V - F - h * up σ Z * o := by
    rw [show up σ (Z * V) = up σ Z * up σ V from Matrix.map_mul, hV, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_add,
      ← Matrix.mul_assoc h _ t, t2, ← Matrix.mul_assoc h _ o]
    simp only [Matrix.mul_assoc]; abel
  rw [Lin, b, d, Der, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  simp only [Matrix.mul_assoc]; abel

/-- DΦ⁺ for Φ = (φ⁻, φ), up to the constant Λ: rows φ, then φ⁺ -/
def DPhi (Z : Matrix ι κ R) (Λ : Matrix κ κ R) : Matrix (ι ⊕ ι) κ R := fromRows Z (up σ Z * Λ)
def J (h : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R := fromBlocks 0 h (-hᵀ) 0
theorem om_eq (h : Matrix ι ι R) (Z : Matrix ι κ R) (Λ : Matrix κ κ R) : om σ h Z Λ = (DPhi σ Z Λ)ᵀ * J h * DPhi σ Z Λ := by
  rw [DPhi, J, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows, om]
  simp only [Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg, Matrix.neg_mul]; abel

/-- **The right side t is ω⁻¹ applied to the covector ZᵀF.** ω invertible and h invertible are enough. -/
theorem t_eq (e : κ ≃ ι ⊕ ι) (h hi : Matrix ι ι R) (Z : Matrix ι κ R) (Λ Λi W : Matrix κ κ R) (il : Λi * Λ = 1) (li : Λ * Λi = 1)
    (ih : hi * h = 1) (Wl : W * om σ h Z Λ = 1) (Wr : om σ h Z Λ * W = 1) {c : Type*} (F : Matrix ι c R) :
    let t := -(Λ * (W * (Zᵀ * F)))
    Z * Λi * t = 0 ∧ h * up σ Z * t = -F := by
  intro t
  set Q := DPhi σ Z Λ
  have o := om_eq σ h Z Λ
  -- Q has a right inverse because the matrices are square
  have l : (W * Qᵀ * J h) * Q = 1 := by rw [← Wl, o]; simp only [Matrix.mul_assoc]; rfl
  have r : Q * (W * Qᵀ * J h) = 1 := by
    have l' : (W * Qᵀ * J h).submatrix id e * Q.submatrix e id = 1 := by
      rw [Matrix.submatrix_mul_equiv]; simpa using l
    have := mul_eq_one_comm.mp l'
    rw [← Matrix.submatrix_mul _ _ e id e Function.bijective_id] at this
    have := congrArg (fun M => M.submatrix e.symm e.symm) this
    simpa [Matrix.submatrix_submatrix] using this
  have r' : (W * Qᵀ * J h)ᵀ * Qᵀ = 1 := by rw [← transpose_mul, r, transpose_one]
  have s : Qᵀ * (J h * Q * (W * (Zᵀ * F))) = Qᵀ * (fromRows F (0 : Matrix ι c R) : Matrix (ι ⊕ ι) c R) := by
    have : Qᵀ * (fromRows F (0 : Matrix ι c R) : Matrix (ι ⊕ ι) c R) = Zᵀ * F := by
      rw [show Qᵀ = fromCols Zᵀ (up σ Z * Λ)ᵀ from transpose_fromRows _ _, fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
    rw [this, ← Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, ← o, ← Matrix.mul_assoc, Wr, Matrix.one_mul]
  have s2 : J h * Q * (W * (Zᵀ * F)) = (fromRows F (0 : Matrix ι c R) : Matrix (ι ⊕ ι) c R) := by
    have := congrArg ((W * Qᵀ * J h)ᵀ * ·) s
    simpa only [← Matrix.mul_assoc _ Qᵀ, r', Matrix.one_mul] using this
  have s3 : J h * Q = fromRows (h * (up σ Z * Λ)) (-(hᵀ * Z)) := by
    rw [show Q = fromRows Z (up σ Z * Λ) from rfl, J, fromBlocks_mul_fromRows]; simp
  rw [s3, fromRows_mul] at s2
  obtain ⟨a, b⟩ := (fromRows_inj.eq_iff.mp s2 : _ ∧ _)
  have ht : hiᵀ * hᵀ = 1 := by rw [← transpose_mul]; rw [mul_eq_one_comm.mp ih, transpose_one]
  constructor
  · have b' : hᵀ * (Z * (W * (Zᵀ * F))) = 0 := by rw [← neg_eq_zero, ← b]; simp [Matrix.mul_assoc]
    have : Z * (W * (Zᵀ * F)) = 0 := by
      have := congrArg (hiᵀ * ·) b'
      simpa only [← Matrix.mul_assoc hiᵀ, ht, Matrix.one_mul, Matrix.mul_zero] using this
    simp only [t, Matrix.mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Λi, il, Matrix.one_mul, this, neg_zero]
  · simp only [t, Matrix.mul_neg]; congr 1; simpa only [Matrix.mul_assoc] using a
end Treschev.N
#print axioms Treschev.N.t_eq
#print axioms Treschev.N.om_invariant
#print axioms Treschev.N.newton_step
