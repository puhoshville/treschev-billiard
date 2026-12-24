import Treschev.N.Big
/-! # n dimensions: the state of the iteration (condition (H)) and its immediate consequences -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the data that do not change along the iteration: angles, the Diophantine constants, values at the origin -/
structure Par (ι : Type*) [Fintype ι] [DecidableEq ι] where
  mu : ι → ℂ
  mn : ∀ i, ‖mu i‖ = 1
  g : ℝ
  g0 : 0 ≤ g
  T : ℕ
  hd : Dio (fun i => mu i * mu i) g T
  Z0 : Matrix ι (ι ⊕ ι) ℂ
  V0 : Matrix ι ι ℂ
  Vi : Matrix ι ι ℂ
  hV : V0 * Vi = 1
  H0 : Matrix ι ι ℂ
  Hi : Matrix ι ι ℂ
  hH : H0 * Hi = 1
  O0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ
  Oi : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ
  hO : O0 * Oi = 1
  Oe : O0 = Z0.transpose * H0 * (Z0 * Matrix.diagonal (lamv fun i => mu i * mu i)) - (Z0 * Matrix.diagonal (lamv fun i => mu i * mu i)).transpose * H0.transpose * Z0
  Oa : ∀ a b, chi a + chi b ≠ 0 → O0 a b = 0
  F0 : ℂ

namespace Par
variable (p : Par ι)
def lam (i : ι) : ℂ := p.mu i * p.mu i
theorem mz (i : ι) : p.mu i ≠ 0 := fun h => by have := p.mn i; rw [h, norm_zero] at this; norm_num at this
theorem ln (i : ι) : ‖p.lam i‖ = 1 := by rw [lam, norm_mul, p.mn, one_mul]
theorem lz (i : ι) : p.lam i ≠ 0 := mul_ne_zero (p.mz i) (p.mz i)
end Par

theorem rot_twice (p : Par ι) (F : Ser (ι ⊕ ι)) : rot p.mz (rot p.mz F) = rot p.lz F := by
  rw [rot_apply, rot_apply, rot_apply, rescale_rescale]; congr 2
  funext s; rcases s with s | s <;> simp [lamv, Par.lam, mul_inv]

/-- **Condition (H)** at radius ρ with tolerance a -/
structure Good (p : Par ι) (ρ : ℝ) (a : ℝ≥0∞) (F : Ser ι) (φ : ι → Ser (ι ⊕ ι)) : Prop where
  h0 : ∀ i, constantCoeff (φ i) = 0
  sm : Sm φ
  sq : Sqr F
  cZ : ∀ i b, constantCoeff (D b (φ i)) = p.Z0 i b
  cV : ∀ l j, constantCoeff (Jac (vv p.mz φ) l j) = p.V0 l j
  cH : ∀ i j, constantCoeff (hM p.lz (SF F) φ i j) = p.H0 i j
  cF : constantCoeff F = p.F0
  nφ : ∀ i, nc (Wb ρ) (φ i) ≤ a
  nZ : ∀ i b, nc (Wb ρ) (D b (φ i) - C (p.Z0 i b)) ≤ a
  nV : ∀ l j, nc (Wn ρ) (Jac (vv p.mz φ) l j - C (p.V0 l j)) ≤ a
  nH : ∀ i j, nc (Wb ρ) (hM p.lz (SF F) φ i j - C (p.H0 i j)) ≤ a
  ns : ∃ ζ e, IsFr p.mz φ ζ e ∧ small ζ e ρ ≤ a
  nF : nc (Wn ρ) (subst (vv p.mz φ) F - C p.F0) ≤ a

/-- a common bound of the entries of a matrix -/
noncomputable def mx {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ≥0∞ := ∑ i, ∑ j, ‖A i j‖ₑ
theorem le_mx {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (i j) : ‖A i j‖ₑ ≤ mx A :=
  (single_le_sum (f := fun j => ‖A i j‖ₑ) (fun _ _ => zero_le) (mem_univ j)).trans
    (single_le_sum (f := fun i => ∑ j, ‖A i j‖ₑ) (fun _ _ => zero_le) (mem_univ i))
theorem mx_fin {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : mx A ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => enorm_ne_top

namespace Par
variable (p : Par ι)
/-- bound of DφΛ -/
noncomputable def z : ℝ≥0∞ := mx p.Z0 + 1
noncomputable def H : ℝ≥0∞ := mx p.H0 + 1
noncomputable def cJ : ℝ≥0∞ := 2 * Fintype.card ι * mx p.Vi
noncomputable def cW : ℝ≥0∞ := 2 * Fintype.card (ι ⊕ ι) * mx p.Oi
/-- constant of the perturbation of the form -/
noncomputable def cO : ℝ≥0∞ := 2 * (3 * (Fintype.card ι : ℝ≥0∞) ^ 2 * (p.z ^ 2 * p.H))
/-- the inverse of the threshold -/
noncomputable def th : ℝ≥0∞ := 2 + 8 * Fintype.card ι + 2 * (Fintype.card ι : ℝ≥0∞) ^ 2 * mx p.Vi + 2 * (Fintype.card (ι ⊕ ι) : ℝ≥0∞) ^ 2 * p.cO * mx p.Oi +
  4 * ENNReal.ofReal (2 * 9 ^ Fintype.card ι)
noncomputable def a0 : ℝ≥0∞ := p.th⁻¹
theorem z_fin : p.z ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨mx_fin _, ENNReal.one_ne_top⟩
theorem H_fin : p.H ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨mx_fin _, ENNReal.one_ne_top⟩
theorem cJ_fin : p.cJ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)) (mx_fin _)
theorem cW_fin : p.cW ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)) (mx_fin _)
theorem cO_fin : p.cO ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
  (ENNReal.mul_ne_top (ENNReal.pow_ne_top p.z_fin) p.H_fin))
theorem th_fin : p.th ≠ ⊤ := by
  have n1 := ENNReal.natCast_ne_top (Fintype.card ι)
  have n2 := ENNReal.natCast_ne_top (Fintype.card (ι ⊕ ι))
  have t := fun k : ℕ => fun [k.AtLeastTwo] => (ENNReal.ofNat_ne_top : (OfNat.ofNat k : ℝ≥0∞) ≠ ⊤)
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofNat_ne_top, ENNReal.mul_ne_top ENNReal.ofNat_ne_top n1⟩, ?_⟩, ?_⟩, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top n1)) (mx_fin _)
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top n2)) p.cO_fin) (mx_fin _)
  · exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
theorem a0_pos : p.a0 ≠ 0 := ENNReal.inv_ne_zero.mpr p.th_fin
theorem th_ne : p.th ≠ 0 := by
  have : (2 : ℝ≥0∞) ≤ p.th := by unfold th; simp only [add_assoc]; exact le_self_add
  exact fun h => by rw [h] at this; simp at this
theorem a0_fin : p.a0 ≠ ⊤ := ENNReal.inv_ne_top.mpr p.th_ne
/-- every summand of the threshold gives a smallness condition -/
theorem use {k : ℝ≥0∞} (h : k ≤ p.th) {a : ℝ≥0∞} (ha : a ≤ p.a0) : k * a ≤ 1 :=
  (mul_le_mul' h ha).trans (ENNReal.mul_inv_le_one _)
theorem u1 : 2 ≤ p.th := by unfold th; simp only [add_assoc]; exact le_self_add
theorem u2 : 8 * (Fintype.card ι : ℝ≥0∞) ≤ p.th := by unfold th; exact le_add_right (le_add_right (le_add_right le_add_self))
theorem u3 : 2 * (Fintype.card ι : ℝ≥0∞) ^ 2 * mx p.Vi ≤ p.th := by unfold th; exact le_add_right (le_add_right le_add_self)
theorem u4 : 2 * (Fintype.card (ι ⊕ ι) : ℝ≥0∞) ^ 2 * p.cO * mx p.Oi ≤ p.th := by unfold th; exact le_add_right le_add_self
theorem u5 : 4 * ENNReal.ofReal (2 * 9 ^ Fintype.card ι) ≤ p.th := by unfold th; exact le_add_self
theorem a1 {a : ℝ≥0∞} (ha : a ≤ p.a0) : a ≤ 1 := (le_mul_of_one_le_left' one_le_two).trans (p.use p.u1 ha)
theorem rY {a b : ℝ≥0∞} (ha : a ≤ p.a0) (hb : b ≤ p.a0) : a + b ≤ 1 ∧ Fintype.card ι * (a + b) ^ 2 ≤ 2⁻¹ := by
  have s : a + b ≤ 2 * p.a0 := by rw [two_mul]; exact add_le_add ha hb
  have s1 : a + b ≤ 1 := s.trans (p.use p.u1 le_rfl)
  refine ⟨s1, ?_⟩
  have : 4 * (Fintype.card ι * (a + b) ^ 2) ≤ 1 := by
    calc _ ≤ 4 * (Fintype.card ι * ((2 * p.a0) * 1)) := by rw [sq]; gcongr
      _ = 8 * (Fintype.card ι : ℝ≥0∞) * p.a0 := by ring
      _ ≤ 1 := p.use p.u2 le_rfl
  rw [← one_div, ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
  refine le_trans ?_ this
  rw [mul_comm]; gcongr; norm_num
end Par

/-- entries of the form -/
theorem om_entry {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ] (σ : R ≃+* R) (h : Matrix ι ι R) (Z : Matrix ι κ R) (d : κ → R) (a b : κ) :
    om σ h Z (Matrix.diagonal d) a b = ∑ j, (∑ i, Z i a * h i j) * (σ (Z j b) * d b) - ∑ j, (∑ i, (σ (Z i a) * d a) * h j i) * Z j b := by
  simp only [om, up, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.diagonal_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
theorem O0_entry (p : Par ι) (a b : ι ⊕ ι) : p.O0 a b = ∑ j, (∑ i, p.Z0 i a * p.H0 i j) * (p.Z0 j b * lamv p.lam b) - ∑ j, (∑ i, (p.Z0 i a * lamv p.lam a) * p.H0 j i) * p.Z0 j b := by
  rw [p.Oe]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]; rfl

/-- a product of three series close to constants -/
theorem triple {β : Type*} {P : (β →₀ ℕ) → ℝ≥0∞} (hP : IsW P) {a z H : ℝ≥0∞} (z1 : 1 ≤ z) (H1 : 1 ≤ H) {x y w : Ser β} {x0 y0 w0 : ℂ}
    (hx : nc P (x - C x0) ≤ a) (hy : nc P (y - C y0) ≤ a) (hw : nc P (w - C w0) ≤ a)
    (ny : nc P y ≤ H) (nx0 : ‖x0‖ₑ ≤ z) (ny0 : ‖y0‖ₑ ≤ H) (nw : nc P w ≤ z) : nc P (x * y * w - C (x0 * y0 * w0)) ≤ 3 * (z ^ 2 * H) * a := by
  have : x * y * w - C (x0 * y0 * w0) = (x - C x0) * y * w + C x0 * (y - C y0) * w + C x0 * C y0 * (w - C w0) := by rw [map_mul, map_mul]; ring
  rw [this]
  have q1 : nc P ((x - C x0) * y * w) ≤ a * H * z := (nc_mul hP _ _).trans (mul_le_mul' ((nc_mul hP _ _).trans (mul_le_mul' hx ny)) nw)
  have q2 : nc P (C x0 * (y - C y0) * w) ≤ z * a * z := (nc_mul hP _ _).trans (mul_le_mul' ((nc_mul hP _ _).trans (mul_le_mul' ((nc_C hP _).le.trans nx0) hy)) nw)
  have q3 : nc P (C x0 * C y0 * (w - C w0)) ≤ z * H * a := (nc_mul hP _ _).trans (mul_le_mul' ((nc_mul hP _ _).trans (mul_le_mul' ((nc_C hP _).le.trans nx0) ((nc_C hP _).le.trans ny0))) hw)
  refine (nc_add _ _).trans ((add_le_add ((nc_add _ _).trans (add_le_add q1 q2)) q3).trans ?_)
  have r0 : z ≤ z ^ 2 := by rw [sq]; exact le_mul_of_one_le_left' z1
  calc _ = z * H * a + z ^ 2 * 1 * a + z * H * a := by ring
    _ ≤ z ^ 2 * H * a + z ^ 2 * H * a + z ^ 2 * H * a := by gcongr
    _ = _ := by ring

/-- the constant term of a series does not matter for the closeness of its resonant part -/
theorem pr_near {P : (ι ⊕ ι →₀ ℕ) → ℝ≥0∞} (g : ι → ℤ) (A : Ser (ι ⊕ ι)) (c : ℂ) (hc : g ≠ 0 → c = 0) : nc P (pr wt g A - C c) ≤ nc P (A - C c) := by
  classical
  refine nc_le fun q => ?_
  rw [map_sub, map_sub, coeff_pr]
  split_ifs with hh
  · exact le_rfl
  · rw [coeff_C]
    split_ifs with hq
    · rw [hc fun h => hh (by rw [hq, h, map_zero])]; simp
    · simp

section
variable {p : Par ι} {ρ : ℝ} {a : ℝ≥0∞} {F : Ser ι} {φ : ι → Ser (ι ⊕ ι)} (G : Good p ρ a F φ) (hρ : 0 < ρ) (ha : a ≤ p.a0)
include G

theorem nc_near {β : Type*} {P : (β →₀ ℕ) → ℝ≥0∞} (hP : IsW P) {A : Ser β} {c : ℂ} {b M : ℝ≥0∞} (h : nc P (A - C c) ≤ b) (hc : ‖c‖ₑ ≤ M) (hb : b ≤ 1) :
    nc P A ≤ M + 1 := by
  calc _ = nc P ((A - C c) + C c) := by rw [sub_add_cancel]
    _ ≤ b + ‖c‖ₑ := (nc_add _ _).trans (add_le_add h (nc_C hP c).le)
    _ ≤ _ := by rw [add_comm]; exact add_le_add hc hb

include ha
include hρ in
theorem Good.z (i b) : nc (Wb ρ) (D b (φ i)) ≤ p.z := nc_near G (isW_ball hρ.le) (G.nZ i b) (le_mx _ _ _) (p.a1 ha)
include hρ in
theorem Good.H (i j) : nc (Wb ρ) (hM p.lz (SF F) φ i j) ≤ p.H := nc_near G (isW_ball hρ.le) (G.nH i j) (le_mx _ _ _) (p.a1 ha)

include hρ in
/-- the inverse Jacobian of v -/
theorem Good.J : ∃ J : Matrix ι ι (Ser ι), Jac (vv p.mz φ) * J = 1 ∧ ∀ i j, nc (Wn ρ) (J i j) ≤ p.cJ := by
  obtain ⟨J, h1, _, h2⟩ := exists_inv_mat (P := Wn ρ) (isW_one hρ.le) (Jac (vv p.mz φ)) p.Vi
    (by rw [show (Jac (vv p.mz φ)).map constantCoeff = p.V0 from Matrix.ext fun i j => G.cV i j]; exact p.hV)
    (a := a) (b := mx p.Vi) (fun i j => by rw [G.cV]; exact G.nV i j) (fun i j => le_mx _ i j)
    ((le_of_eq (by ring)).trans (p.use p.u3 ha))
  exact ⟨J, h1, h2⟩

theorem Good.adapted (hρ : 0 < ρ) : ∃ ζ e, IsFr p.mz φ ζ e ∧ small ζ e ρ ≤ a ∧ Adapted ζ e := by
  obtain ⟨ζ, e, h, s⟩ := G.ns
  obtain ⟨J, hJ, _⟩ := G.J hρ ha
  exact ⟨ζ, e, h, s, frame_adapted p.mz G.h0 G.sm hJ h⟩

omit G in
/-- smallness for Lemma 1 -/
theorem small_ok {s : ℝ≥0∞} (hs : s ≤ a) : ENNReal.ofReal (2 * 9 ^ Fintype.card ι) * (s * (1 - s)⁻¹) ≤ 1 / 2 := by
  have h := hs.trans ha
  have s2 : 2 * s ≤ 1 := p.use p.u1 h
  have i2 : (1 - s)⁻¹ ≤ 2 := by
    rw [ENNReal.inv_le_iff_inv_le, ENNReal.le_sub_iff_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top (p.a1 h)) (p.a1 h)]
    have : s ≤ 2⁻¹ := by
      rw [← one_div, ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]; exact s2
    exact (add_le_add le_rfl this).trans ENNReal.inv_two_add_inv_two.le
  rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
  calc _ ≤ ENNReal.ofReal (2 * 9 ^ Fintype.card ι) * (s * 2) * 2 := by gcongr
    _ = 4 * ENNReal.ofReal (2 * 9 ^ Fintype.card ι) * s := by ring
    _ ≤ 1 := p.use p.u5 h

omit G ha in
theorem const_rot (h : ∀ i, p.mu i ≠ 0) (x : Ser (ι ⊕ ι)) : constantCoeff (rot h x) = constantCoeff x := const_rescale _ _

include hρ in
/-- the symplectic form and its average are close to a constant invertible matrix -/
theorem Good.om : ∃ W Wa : Matrix (ι ⊕ ι) (ι ⊕ ι) (Ser (ι ⊕ ι)),
    W * om (rot p.lz) (hM p.lz (SF F) φ) (ZM φ) (LM p.lam) = 1 ∧ om (rot p.lz) (hM p.lz (SF F) φ) (ZM φ) (LM p.lam) * W = 1 ∧
    Wa * avg wt chi (om (rot p.lz) (hM p.lz (SF F) φ) (ZM φ) (LM p.lam)) = 1 ∧ avg wt chi (om (rot p.lz) (hM p.lz (SF F) φ) (ZM φ) (LM p.lam)) * Wa = 1 ∧
    (∀ i j, nc (Wb ρ) (W i j) ≤ p.cW) ∧ ∀ i j, nc (Wb ρ) (Wa i j) ≤ p.cW := by
  have hP := isW_ball (ι := ι) hρ.le
  have cr : ∀ x : Ser (ι ⊕ ι), constantCoeff (rot p.lz x) = constantCoeff x := fun x => const_rescale _ _
  have rC : ∀ c : ℂ, rot p.lz (C c) = C c := fun c => by have := rot_C p.lz c; rw [RingEquiv.symm_apply_eq] at this; exact this.symm
  have lin1 : ∀ a', ‖lamv p.lam a'‖ₑ = 1 := lamv_norm p.ln
  have x0 : ∀ i b, ‖p.Z0 i b‖ₑ ≤ p.z := fun i b => (le_mx _ _ _).trans le_self_add
  have y0 : ∀ i j, ‖p.H0 i j‖ₑ ≤ p.H := fun i j => (le_mx _ _ _).trans le_self_add
  have rn : ∀ i b, nc (Wb ρ) (rot p.lz (D b (φ i)) * C (lamv p.lam b)) ≤ p.z := fun i b => by
    refine (nc_mul hP _ _).trans ?_; rw [nc_C hP, lin1, mul_one, nc_rot p.ln]; exact G.z hρ ha i b
  have rd : ∀ i b, nc (Wb ρ) (rot p.lz (D b (φ i)) * C (lamv p.lam b) - C (p.Z0 i b * lamv p.lam b)) ≤ a := fun i b => by
    have : rot p.lz (D b (φ i)) * C (lamv p.lam b) - C (p.Z0 i b * lamv p.lam b) = rot p.lz (D b (φ i) - C (p.Z0 i b)) * C (lamv p.lam b) := by
      rw [map_sub, rC, sub_mul, map_mul]
    rw [this]; refine (nc_mul hP _ _).trans ?_; rw [nc_C hP, lin1, mul_one, nc_rot p.ln]; exact G.nZ i b
  have rz : ∀ i b, ‖p.Z0 i b * lamv p.lam b‖ₑ ≤ p.z := fun i b => by rw [enorm_mul, lin1, mul_one]; exact x0 i b
  have en := om_entry (rot p.lz) (hM p.lz (SF F) φ) (ZM φ) (fun b => C (lamv p.lam b))
  have eL : LM p.lam = Matrix.diagonal fun b => (C (lamv p.lam b) : Ser (ι ⊕ ι)) := rfl
  rw [← eL] at en
  generalize Treschev.N.om (rot p.lz) (hM p.lz (SF F) φ) (ZM φ) (LM p.lam) = Om at en ⊢
  have cO : ∀ a' b', constantCoeff (Om a' b') = p.O0 a' b' := fun a' b' => by
    rw [en, O0_entry]
    simp only [map_sub, map_sum, map_mul, cr, ZM, G.cZ, G.cH, constantCoeff_C]
  have nO : ∀ a' b', nc (Wb ρ) (Om a' b' - C (p.O0 a' b')) ≤ p.cO * a := fun a' b' => by
    have e2 : Om a' b' - C (p.O0 a' b') = ∑ j, ∑ i, (D a' (φ i) * hM p.lz (SF F) φ i j * (rot p.lz (D b' (φ j)) * C (lamv p.lam b')) - C (p.Z0 i a' * p.H0 i j * (p.Z0 j b' * lamv p.lam b'))) -
        ∑ j, ∑ i, ((rot p.lz (D a' (φ i)) * C (lamv p.lam a')) * hM p.lz (SF F) φ j i * D b' (φ j) - C ((p.Z0 i a' * lamv p.lam a') * p.H0 j i * p.Z0 j b')) := by
      rw [en, O0_entry]
      simp only [sum_mul, map_sum, map_sub, sum_sub_distrib, ZM]; abel
    have sm : ∀ f : ι → ι → Ser (ι ⊕ ι), (∀ j i, nc (Wb ρ) (f j i) ≤ 3 * (p.z ^ 2 * p.H) * a) → nc (Wb ρ) (∑ j, ∑ i, f j i) ≤ (Fintype.card ι : ℝ≥0∞) ^ 2 * (3 * (p.z ^ 2 * p.H) * a) := fun f hf => by
      refine (nc_sum _ _).trans ((sum_le_sum fun j _ => (nc_sum _ _).trans (sum_le_sum fun i _ => hf j i)).trans (le_of_eq ?_))
      rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]; ring
    rw [e2]
    refine (nc_sub _ _).trans ((add_le_add (sm _ fun j i => ?_) (sm _ fun j i => ?_)).trans (le_of_eq (by unfold Par.cO; ring)))
    · exact triple hP le_add_self le_add_self (G.nZ i a') (G.nH i j) (rd j b') (G.H hρ ha i j) (x0 _ _) (y0 _ _) (rn j b')
    · exact triple hP le_add_self le_add_self (rd i a') (G.nH j i) (G.nZ j b') (G.H hρ ha j i) (rz _ _) (y0 _ _) (G.z hρ ha j b')
  have hs : 2 * (Fintype.card (ι ⊕ ι) : ℝ≥0∞) ^ 2 * (p.cO * a) * mx p.Oi ≤ 1 := (le_of_eq (by ring)).trans (p.use p.u4 ha)
  have nz : ∀ a' b' : ι ⊕ ι, -((chi a' : ι → ℤ) + chi b') ≠ 0 → p.O0 a' b' = 0 := fun a' b' h => p.Oa a' b' fun h' => h (by rw [h', neg_zero])
  have aC : ∀ a' b', avg wt chi Om a' b' = pr wt (-(chi a' + chi b')) (Om a' b') := fun _ _ => rfl
  have ca : ∀ a' b', constantCoeff (avg wt chi Om a' b') = p.O0 a' b' := fun a' b' => by
    rw [aC, ← coeff_zero_eq_constantCoeff_apply, coeff_pr, map_zero, coeff_zero_eq_constantCoeff_apply, cO]
    split_ifs with hh
    · rfl
    · exact (nz a' b' fun h => hh h.symm).symm
  have na : ∀ a' b', nc (Wb ρ) (avg wt chi Om a' b' - C (p.O0 a' b')) ≤ p.cO * a := fun a' b' => (pr_near _ _ _ (nz a' b')).trans (nO a' b')
  obtain ⟨W, w1, w2, w3⟩ := exists_inv_mat hP Om p.Oi (by rw [show Om.map constantCoeff = p.O0 from Matrix.ext cO]; exact p.hO) (a := p.cO * a) (b := mx p.Oi)
    (fun i j => by rw [cO]; exact nO i j) (fun i j => le_mx _ i j) hs
  obtain ⟨Wa, v1, v2, v3⟩ := exists_inv_mat hP (avg wt chi Om) p.Oi (by rw [show (avg wt chi Om).map constantCoeff = p.O0 from Matrix.ext ca]; exact p.hO) (a := p.cO * a) (b := mx p.Oi)
    (fun i j => by rw [ca]; exact na i j) (fun i j => le_mx _ i j) hs
  exact ⟨W, Wa, w2, w1, v2, v1, w3, v3⟩

include hρ in
theorem Good.hinv : ∃ hi : Matrix ι ι (Ser (ι ⊕ ι)), hi * hM p.lz (SF F) φ = 1 := by
  -- only the formal inverse is needed: a determinant with nonzero constant term
  have d : IsUnit (hM p.lz (SF F) φ).det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    rw [show (constantCoeff : Ser (ι ⊕ ι) →+* ℂ).mapMatrix (hM p.lz (SF F) φ) = p.H0 from Matrix.ext fun i j => G.cH i j]
    exact Matrix.isUnit_det_of_right_inverse p.hH
  exact ⟨_, Matrix.nonsing_inv_mul _ d⟩
end
end Treschev.N
#print axioms Treschev.N.Good.om
#print axioms Treschev.N.Good.hinv
#print axioms Treschev.N.Good.adapted
