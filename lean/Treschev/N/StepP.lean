import Treschev.N.Imp
import Treschev.N.StepU
/-! # n dimensions: stability of condition (H) under φ ↦ φ + u -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section basic
variable (p : Par ι) {ρ : ℝ} (hρ : 0 ≤ ρ) {φ : ι → Ser (ι ⊕ ι)} (h0 : ∀ i, constantCoeff (φ i) = 0) {a : ℝ≥0∞} (ha : a ≤ p.a0) (nφ : ∀ i, nc (Wb ρ) (φ i) ≤ a)
include hρ h0 ha nφ
theorem ymb (i) : nc (Wb ρ) (ym p.mz φ i) ≤ a := (nc_rot_symm p.mn p.mz _ _).le.trans (nφ i)
theorem ypb (i) : nc (Wb ρ) (yp p.mz φ i) ≤ a := (nc_rot p.mn p.mz _ _).le.trans (nφ i)
theorem asq : Fintype.card ι * a ^ 2 ≤ 2⁻¹ := le_trans (by gcongr; exact le_self_add) (p.rY ha ha).2
theorem mz_le (l) : nc (Wb ρ) (mz p.mz φ l) ≤ 1 :=
  (mm_bound (isW_ball hρ) (ym0 p.mz h0) (yp0 p.mz h0) (ymb p hρ h0 ha nφ) (ypb p hρ h0 ha nφ) (asq p hρ h0 ha nφ) l).trans (by rw [two_mul]; exact (p.rY ha ha).1)
theorem Gz_le : nc (Wb ρ) (Gz p.mz φ) ≤ 3 := GG_bound (isW_ball hρ) (ym0 p.mz h0) (yp0 p.mz h0) (ymb p hρ h0 ha nφ) (ypb p hρ h0 ha nφ) (asq p hρ h0 ha nφ)
theorem Gzi_le : nc (Wb ρ) (Gz p.mz φ)⁻¹ ≤ 1 := GG_inv (isW_ball hρ) (ym0 p.mz h0) (yp0 p.mz h0) (ymb p hρ h0 ha nφ) (ypb p hρ h0 ha nφ) (asq p hρ h0 ha nφ)
omit ha nφ hρ in
theorem gam_inv : gam p.mz φ * fd (Gz p.mz φ)⁻¹ = 1 := by
  have G1 : Gz p.mz φ * (Gz p.mz φ)⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (by rw [Gz0 p.mz h0]; norm_num)
  rw [gam, ← fd_mul, G1]; have := fd_C (ι := ι) 1; rwa [map_one, map_one] at this

/-- increments of m and G are linear in u -/
theorem mz_diff {u : ι → Ser (ι ⊕ ι)} (u0 : ∀ i, constantCoeff (u i) = 0) {b : ℝ≥0∞} (hu : ∀ i, nc (Wb ρ) (u i) ≤ b) (hb : b * p.th ≤ 1) :
    (∀ l, nc (Wb ρ) (mz p.mz (φ + u) l - mz p.mz φ l) ≤ 3 * p.th * b) ∧ nc (Wb ρ) (Gz p.mz (φ + u) - Gz p.mz φ) ≤ 3 * p.th * b := by
  have hP := isW_ball (ι := ι) hρ
  set w := el (ym p.mz φ) (yp p.mz φ)
  set ω := el (ym p.mz u) (yp p.mz u)
  have w0 : ∀ s, constantCoeff (w s) = 0 := by rintro (s | s); exacts [ym0 p.mz h0 s, yp0 p.mz h0 s]
  have o0 : ∀ s, constantCoeff (ω s) = 0 := by rintro (s | s); exacts [ym0 p.mz u0 s, yp0 p.mz u0 s]
  have wω : w + ω = el (ym p.mz (φ + u)) (yp p.mz (φ + u)) := by
    funext s; rcases s with s | s
    · exact (map_add (rot p.mz).symm _ _).symm
    · exact (map_add (rot p.mz) _ _).symm
  have h1 : ∀ i, constantCoeff ((φ + u) i) = 0 := fun i => by rw [Pi.add_apply, map_add, h0, u0, add_zero]
  have hω : ∀ s, nc (Wb ρ) (ω s) ≤ b * p.th * p.a0 := fun s => by
    rw [mul_assoc, Par.a0, ENNReal.mul_inv_cancel p.th_ne p.th_fin, mul_one]
    rcases s with s | s
    · exact (nc_rot_symm p.mn p.mz _ _).le.trans (hu s)
    · exact (nc_rot p.mn p.mz _ _).le.trans (hu s)
  -- the lifts
  set yh : ι → Ser ((ι ⊕ ι) ⊕ (ι ⊕ ι)) := fun i => em (ym p.mz φ i) + tr (Sum.inl i)
  set yh' : ι → Ser ((ι ⊕ ι) ⊕ (ι ⊕ ι)) := fun i => em (yp p.mz φ i) + tr (Sum.inr i)
  have eh : (fun s => em (w s) + tr s : ι ⊕ ι → Ser ((ι ⊕ ι) ⊕ (ι ⊕ ι))) = Sum.elim yh yh' := by funext i; rcases i with i | i <;> rfl
  have y0 : ∀ i, constantCoeff (yh i) = 0 := fun i => hw0 w0 (Sum.inl i)
  have y0' : ∀ i, constantCoeff (yh' i) = 0 := fun i => hw0 w0 (Sum.inr i)
  have yb : ∀ i, nc (Ph (Wb ρ) p.a0) (yh i) ≤ a + p.a0 := fun i => (nc_add _ _).trans (add_le_add ((nc_em _ _ _).trans (ymb p hρ h0 ha nφ i)) (nc_tr hP _ _).le)
  have yb' : ∀ i, nc (Ph (Wb ρ) p.a0) (yh' i) ≤ a + p.a0 := fun i => (nc_add _ _).trans (add_le_add ((nc_em _ _ _).trans (ypb p hρ h0 ha nφ i)) (nc_tr hP _ _).le)
  obtain ⟨g1, g2⟩ := p.rY ha le_rfl
  have hPh := isW_Ph (κ := ι ⊕ ι) hP p.a0_fin
  have hh : HasSubst (Sum.elim yh yh') := hs_sum y0 y0'
  have cx : ∀ s, constantCoeff ((Sum.elim yh yh') s) = 0 := by rintro (s | s); exacts [y0 s, y0' s]
  constructor
  · intro l
    set T := mm (fun i => X (Sum.inl i)) (fun i => (X (Sum.inr i) : Ser (ι ⊕ ι))) l
    have hT : nc (Ph (Wb ρ) p.a0) (hat w T) ≤ 2 := by
      have : hat w T = mm yh yh' l := by
        rw [hat, eh, mm_map cx (X0 _) (X0 _)]; congr 1 <;> funext i <;> rw [subst_X hh] <;> rfl
      rw [this]; refine (mm_bound hPh y0 y0' yb yb' g2 l).trans ?_
      calc _ ≤ 2 * 1 := mul_le_mul' le_rfl g1
        _ = 2 := mul_one _
    have ev : ∀ {y y' : ι → Ser (ι ⊕ ι)}, (∀ i, constantCoeff (y i) = 0) → (∀ i, constantCoeff (y' i) = 0) → subst (el y y') T = mm y y' l := fun {y y'} h h' => by
      have hs := hs_el h h'
      rw [mm_map (by rintro (s | s); exacts [h s, h' s]) (X0 _) (X0 _)]; congr 1 <;> funext i <;> rw [subst_X hs] <;> rfl
    have := rem_one w0 hP hT o0 hb hω
    rw [wω, ev (ym0 p.mz h1) (yp0 p.mz h1), ev (ym0 p.mz h0) (yp0 p.mz h0)] at this
    refine this.trans ?_
    calc b * p.th * 2 ≤ b * p.th * 3 := by gcongr; norm_num
      _ = _ := by ring
  · set T := GG (fun i => X (Sum.inl i)) (fun i => (X (Sum.inr i) : Ser (ι ⊕ ι)))
    have hT : nc (Ph (Wb ρ) p.a0) (hat w T) ≤ 3 := by
      have : hat w T = GG yh yh' := by
        rw [hat, eh, GG_map cx (X0 _) (X0 _)]; congr 1 <;> funext i <;> rw [subst_X hh] <;> rfl
      rw [this]; exact GG_bound hPh y0 y0' yb yb' g2
    have ev : ∀ {y y' : ι → Ser (ι ⊕ ι)}, (∀ i, constantCoeff (y i) = 0) → (∀ i, constantCoeff (y' i) = 0) → subst (el y y') T = GG y y' := fun {y y'} h h' => by
      have hs := hs_el h h'
      rw [GG_map (by rintro (s | s); exacts [h s, h' s]) (X0 _) (X0 _)]; congr 1 <;> funext i <;> rw [subst_X hs] <;> rfl
    have := rem_one w0 hP hT o0 hb hω
    rw [wω, ev (ym0 p.mz h1) (yp0 p.mz h1), ev (ym0 p.mz h0) (yp0 p.mz h0)] at this
    exact this.trans (le_of_eq (by ring))
end basic

/-! ### Constants -/
section constants
variable (p : Par ι)
noncomputable def Lr (ι : Type*) [Fintype ι] (δ : ℝ) : ℝ := δ⁻¹ ^ (2 * Fintype.card ι)
noncomputable def tt (ι : Type*) [Fintype ι] : ℝ≥0∞ := ENNReal.ofReal (2 ^ Fintype.card ι)
/-- dm/b -/
noncomputable def k1 : ℝ≥0∞ := 3 * p.th
/-- size of the correction of the argument of v, resp. of ζ -/
noncomputable def k2 : ℝ≥0∞ := 2 * (Fintype.card ι * (ENNReal.ofReal 1 * p.cJ * k1 p))
noncomputable def k3 (δ : ℝ) : ℝ≥0∞ := 2 * (Fintype.card ι * (ENNReal.ofReal (Lr ι δ) * p.cJ * (k1 p + ENNReal.ofReal (Lr ι δ) * k1 p)))
/-- the smallness conditions of the two implicit functions -/
noncomputable def k4 (L δ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (MM p L * ((δ / Fintype.card ι)⁻¹) ^ 2)
/-- size of e' - e -/
noncomputable def k5 (δ : ℝ) : ℝ≥0∞ :=
  (k1 p + 3 * ENNReal.ofReal (Lr ι δ) * (ENNReal.ofReal (Lr ι δ) * tt ι * k1 p + ENNReal.ofReal (Lr ι δ) * (tt ι * (2 * (iy ι δ * k3 p δ))) * 3)) * (ENNReal.ofReal (Lr ι δ) * tt ι)
noncomputable def k6 (δ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (sl ι (1 - δ) * δ⁻¹) * (Fintype.card ι * k3 p δ + k5 p δ)
/-- change of h and of F∘v -/
noncomputable def k7 (δ : ℝ) : ℝ≥0∞ := (4 * yi p δ) * ((2 * yi p δ) * (yi p δ * (lf ι δ * kF p)))
noncomputable def k8 (δ : ℝ) : ℝ≥0∞ := ENNReal.ofReal 1 * (tt ι * (2 * (iy ι δ * k2 p))) * kF p
noncomputable def f4 (δ : ℝ) : ℝ≥0∞ :=
  1 + p.th + iy ι δ + iy ι δ * k1 p + k6 p δ + k7 p δ + k8 p δ + 4 * yi p δ + k4 p 1 δ * k2 p + k4 p (Lr ι δ) δ * k3 p δ

theorem f4_big [Nonempty ι] : Big (f4 p) := by
  have n1 := Big.const (ENNReal.natCast_ne_top (Fintype.card ι))
  have t := Big.const (c := 2) ENNReal.ofNat_ne_top
  have t3 := Big.const (c := 3) ENNReal.ofNat_ne_top
  have t4 := Big.const (c := 4) ENNReal.ofNat_ne_top
  have o := Big.const (c := 1) ENNReal.one_ne_top
  have o' := Big.const (c := ENNReal.ofReal 1) ENNReal.ofReal_ne_top
  have h := Big.const p.th_fin
  have J := Big.const p.cJ_fin
  have k := Big.const (kF_fin p)
  have y := yi_big p
  have l := lf_big (ι := ι)
  have i := iy_big (ι := ι)
  have T : Big fun _ => tt ι := Big.const ENNReal.ofReal_ne_top
  have L : Big fun δ => ENNReal.ofReal (Lr ι δ) := (Big.X.pow (2 * Fintype.card ι)).mono fun δ d0 _ => by rw [Lr, ENNReal.ofReal_pow (inv_pos.mpr d0).le]
  have b1 : Big fun _ => k1 p := t3.mul h
  have b2 : Big fun _ => k2 p := t.mul (n1.mul ((o'.mul J).mul b1))
  have b3 : Big (k3 p) := t.mul (n1.mul ((L.mul J).mul (b1.add (L.mul b1))))
  have c0 : 0 ≤ p.cJ.toReal := ENNReal.toReal_nonneg
  have b4 : ∀ {L' : ℝ → ℝ}, (∀ δ, 0 < δ → 0 ≤ L' δ) → (Big fun δ => ENNReal.ofReal (L' δ)) → Big fun δ => k4 p (L' δ) δ := fun {L'} h0 hL => by
    refine (((Big.const (c := ENNReal.ofReal (8 * Fintype.card ι * (p.cJ.toReal + 1) * 2 ^ Fintype.card ι)) ENNReal.ofReal_ne_top).mul (hL.pow 2)).mul (i.pow 2)).mono fun δ d0 _ => ?_
    have := h0 δ d0
    rw [iy, ← ENNReal.ofReal_pow this, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), k4, MM]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have b5 : Big (k5 p) := (b1.add ((t3.mul L).mul (((L.mul T).mul b1).add ((L.mul (T.mul (t.mul (i.mul b3)))).mul t3)))).mul (L.mul T)
  have s : Big fun δ => ENNReal.ofReal (sl ι (1 - δ) * δ⁻¹) := by
    refine ((Big.const (c := ENNReal.ofReal (144 * (Fintype.card ι : ℝ) ^ 2 * (Real.exp 1 ^ 2 * (2 * (8 * 8 ^ (Fintype.card ι + 3)))))) ENNReal.ofReal_ne_top).mul (Big.X.pow (Fintype.card ι + 4))).mono fun δ d0 _ => ?_
    rw [← ENNReal.ofReal_pow (inv_pos.mpr d0).le, ← ENNReal.ofReal_mul (by positivity), sl, sub_sub_cancel]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show (4 : ℝ) * (2 / δ) = 8 * δ⁻¹ by rw [div_eq_mul_inv]; ring, mul_pow]; ring
  have b6 : Big (k6 p) := s.mul ((n1.mul b3).add b5)
  have b7 : Big (k7 p) := (t4.mul y).mul ((t.mul y).mul (y.mul (l.mul k)))
  have b8 : Big (k8 p) := (o'.mul (T.mul (t.mul (i.mul b2)))).mul k
  exact ((((((((o.add h).add i).add (i.mul b1)).add b6).add b7).add b8).add (t4.mul y)).add ((b4 (L' := fun _ => 1) (fun _ _ => zero_le_one) o').mul b2)).add
    ((b4 (L' := Lr ι) (fun δ d0 => by unfold Lr; positivity) L).mul b3)
end constants

/-- **Stability of condition (H).** -/
theorem persist [Nonempty ι] {p : Par ι} {ρ : ℝ} {a b : ℝ≥0∞} {F : Ser ι} {φ u : ι → Ser (ι ⊕ ι)} (G : Good p ρ a F φ) (ρ1 : ρ ≤ 1) {δ : ℝ} (d0 : 0 < δ)
    (dr : (5 + Fintype.card ι) * δ < ρ) (su : Sm u) (hu : ∀ i, nc (Wb ρ) (u i) ≤ b) (o3 : ∀ i, Eqn 3 (u i) 0) (hs : a + f4 p δ * b ≤ p.a0) (hs1 : f4 p δ * b ≤ 1) :
    Good p (ρ - (5 + Fintype.card ι) * δ) (a + f4 p δ * b) F (φ + u) := by
  have n1 := n_pos (ι := ι)
  have nδ : 0 ≤ Fintype.card ι * δ := by positivity
  have dr' : 5 * δ + Fintype.card ι * δ < ρ := by rw [← add_mul]; exact dr
  set R := ρ - (5 + Fintype.card ι) * δ with hR
  have eR : R = ρ - 5 * δ - Fintype.card ι * δ := by simp only [R]; ring
  have R0 : 0 < R := by rw [eR]; linarith
  have ha : a ≤ p.a0 := le_self_add.trans hs
  obtain ⟨r1, r2, r3, r4, r5⟩ := rad ρ1 d0 (by linarith : 2 * δ < ρ)
  have hρ : 0 < ρ := by linarith
  have hP := isW_ball (ι := ι) hρ.le
  have hQ := isW_ball (ι := ι) r4.le
  have hW := isW_one (ι := ι) r3.le
  have Rρ : R ≤ ρ - δ := by rw [eR]; linarith
  -- the summands of f4
  have part : ∀ {x : ℝ≥0∞}, x ≤ f4 p δ → x * b ≤ f4 p δ * b := fun h => mul_le_mul' h le_rfl
  have q1 : 1 ≤ f4 p δ := by unfold f4; simp only [add_assoc]; exact le_self_add
  have q2 : p.th ≤ f4 p δ := by unfold f4; exact le_add_right (le_add_right (le_add_right (le_add_right (le_add_right (le_add_right (le_add_right (le_add_right le_add_self)))))))
  have q3 : iy ι δ ≤ f4 p δ := by unfold f4; exact le_add_right (le_add_right (le_add_right (le_add_right (le_add_right (le_add_right (le_add_right le_add_self))))))
  have q4 : iy ι δ * k1 p ≤ f4 p δ := by unfold f4; exact le_add_right (le_add_right (le_add_right (le_add_right (le_add_right (le_add_right le_add_self)))))
  have q5 : k6 p δ ≤ f4 p δ := by unfold f4; exact le_add_right (le_add_right (le_add_right (le_add_right (le_add_right le_add_self))))
  have q6 : k7 p δ ≤ f4 p δ := by unfold f4; exact le_add_right (le_add_right (le_add_right (le_add_right le_add_self)))
  have q7 : k8 p δ ≤ f4 p δ := by unfold f4; exact le_add_right (le_add_right (le_add_right le_add_self))
  have q8 : 4 * yi p δ ≤ f4 p δ := by unfold f4; exact le_add_right (le_add_right le_add_self)
  have q9 : k4 p 1 δ * k2 p ≤ f4 p δ := by unfold f4; exact le_add_right le_add_self
  have q10 : k4 p (Lr ι δ) δ * k3 p δ ≤ f4 p δ := by unfold f4; exact le_add_self
  have u0 : ∀ i, constantCoeff (u i) = 0 := fun i => by rw [(o3 i).const, map_zero]
  set φ' := φ + u
  have h0' : ∀ i, constantCoeff (φ' i) = 0 := fun i => by simp only [φ']; rw [Pi.add_apply, map_add, G.h0, u0, add_zero]
  have sm' : Sm φ' := G.sm.add su
  set a' := a + f4 p δ * b
  have nφ' : ∀ i, nc (Wb ρ) (φ' i) ≤ a' := fun i => (nc_add _ _).trans (add_le_add (G.nφ i) ((hu i).trans ((one_mul b).ge.trans (part q1))))
  obtain ⟨dm, dG⟩ := mz_diff p hρ.le G.h0 ha G.nφ u0 hu ((mul_comm _ _).le.trans ((part q2).trans hs1))
  have dm : ∀ l, nc (Wb ρ) (mz p.mz φ' l - mz p.mz φ l) ≤ k1 p * b := dm
  have dG : nc (Wb ρ) (Gz p.mz φ' - Gz p.mz φ) ≤ k1 p * b := dG
  have dv : ∀ l, nc (Wn ρ) (vv p.mz φ' l - vv p.mz φ l) ≤ k1 p * b := fun l => by rw [vv, vv, ← fd_sub]; exact (nc_fd _ _).trans (dm l)
  have hy : ρ - δ + Fintype.card ι * (δ / Fintype.card ι) ≤ ρ := by rw [mul_div_cancel₀ _ (by linarith : (Fintype.card ι : ℝ) ≠ 0)]; linarith
  have y0 : 0 < δ / Fintype.card ι := by positivity
  -- Jacobian of v'
  have cV' : ∀ l j, constantCoeff (Jac (vv p.mz φ') l j) = p.V0 l j := fun l j => by
    rw [← G.cV l j]
    have e1 : ∀ i, Eqn 3 (φ' i) (φ i) := fun i => by have := (Eqn.refl 3 (φ i)).add (o3 i); rwa [add_zero] at this
    have e2 : Eqn 3 (mz p.mz φ' l) (mz p.mz φ l) := Eqn.mm (ym0 p.mz h0') (yp0 p.mz h0') (ym0 p.mz G.h0) (yp0 p.mz G.h0) (fun i => (e1 i).rescale _) (fun i => (e1 i).rescale _) l
    exact ((e2.subst_right (fun _ => constantCoeff_X _)).D j).const (n := 1)
  have nV' : ∀ l j, nc (Wn (ρ - δ)) (Jac (vv p.mz φ') l j - C (p.V0 l j)) ≤ a' := fun l j => by
    have : Jac (vv p.mz φ') l j - C (p.V0 l j) = (Jac (vv p.mz φ) l j - C (p.V0 l j)) + D j (vv p.mz φ' l - vv p.mz φ l) := by
      rw [map_sub]; simp only [Jac]; ring
    rw [this]
    refine (nc_add _ _).trans (add_le_add ((Wn_mono r3.le (by linarith) _).trans (G.nV l j)) ((D_one r3.le hρ y0 hy j _).trans ((mul_le_mul' le_rfl (dv l)).trans ?_)))
    calc _ = (iy ι δ * k1 p) * b := by rw [iy]; ring
      _ ≤ _ := part q4
  obtain ⟨J', hJ', _, nJ'⟩ := exists_inv_mat (P := Wn (ρ - δ)) hW (Jac (vv p.mz φ')) p.Vi
    (by rw [show (Jac (vv p.mz φ')).map constantCoeff = p.V0 from Matrix.ext fun i j => cV' i j]; exact p.hV)
    (a := a') (b := mx p.Vi) (fun i j => by rw [cV']; exact nV' i j) (fun i j => le_mx _ i j) ((le_of_eq (by ring)).trans (p.use p.u3 hs))
  have nJ' : ∀ i j, nc (Wn (ρ - δ)) (J' i j) ≤ p.cJ := nJ'
  obtain ⟨J, hJ, nJ⟩ := G.J hρ ha
  have vb : ∀ l, nc (Wn ρ) (vv p.mz φ l) ≤ 1 := fun l => (nc_fd _ _).trans (mz_le p hρ.le G.h0 ha G.nφ l)
  have vb' : ∀ l, nc (Wn ρ) (vv p.mz φ' l) ≤ 1 := fun l => (nc_fd _ _).trans (mz_le p hρ.le h0' hs nφ' l)
  have L1 : 1 ≤ Lr ι δ := one_le_pow₀ ((one_le_inv₀ d0).mpr r2)
  -- F∘v'
  have nF' : nc (Wn (ρ - δ)) (subst (vv p.mz φ') F - C p.F0) ≤ a' := by
    have hX : ∀ K : ι →₀ ℕ, nc (Wn (ρ - δ)) (∏ i, (X i : Ser ι) ^ K i) ≤ ENNReal.ofReal 1 * Wn (ρ - δ) K := fun K => by rw [ENNReal.ofReal_one, one_mul]; exact X_prod K
    obtain ⟨η, e0, _, e2, _, e4⟩ := imp p hW (z := X) (fun _ => constantCoeff_X _) d0 r2 (by linarith : δ < ρ) le_rfl hX (vv p.mz φ) J hJ vb (fun i l => (Wn_mono r3.le (by linarith) _).trans (nJ i l))
      (fun l => vv p.mz φ' l - vv p.mz φ l) (fun l => by rw [map_sub, vv0 p.mz h0', vv0 p.mz G.h0, sub_zero]) (A := k1 p * b) (fun l => (Wn_mono r3.le (by linarith) _).trans (dv l))
      (by
        calc _ = (k4 p 1 δ * k2 p) * b := by unfold k4 k2; ring
          _ ≤ _ := (part q9).trans hs1)
    have hη : HasSubst (X + η : ι → Ser ι) := HasSubst.X.add (hasSubst_of_constantCoeff_zero e0)
    have ev : (fun l => subst (X + η) (vv p.mz φ l)) = vv p.mz φ' := funext fun l => by rw [e2, subst_self]; simp
    have hv := hasSubst_of_constantCoeff_zero (vv0 p.mz G.h0)
    have t := e4 (subst (vv p.mz φ) F)
    rw [subst_comp_subst_apply hv hη, ev, subst_self] at t
    have Fb : nc (Wn ρ) (subst (vv p.mz φ) F) ≤ kF p := nc_near G (isW_one hρ.le) G.nF le_rfl (p.a1 ha)
    have : subst (vv p.mz φ') F - C p.F0 = (subst (vv p.mz φ) F - C p.F0) + (subst (vv p.mz φ') F - subst (vv p.mz φ) F) := by ring
    rw [this]
    refine (nc_add _ _).trans (add_le_add ((Wn_mono r3.le (by linarith) _).trans G.nF) (t.trans ((mul_le_mul' le_rfl Fb).trans ?_)))
    calc _ = k8 p δ * b := by unfold k8 k2 tt iy; ring
      _ ≤ _ := part q7
  -- ζ'
  obtain ⟨ζ, e, h, sz, ad, hN⟩ := G.pow ρ1 ha d0 (by linarith)
  have hz := hasSubst_of_constantCoeff_zero h.z0
  have cz : ∀ Q : Ser ι, nc (Wb (ρ - 2 * δ)) (subst ζ Q) ≤ ENNReal.ofReal (Lr ι δ) * nc (Wn (ρ - δ)) Q := fun Q => by
    have := (Loc.sb hz).norm (P := Wb (ρ - 2 * δ)) (Q := Wn (ρ - δ)) (B := ENNReal.ofReal (Lr ι δ)) (fun N => by rw [sb_mono]; exact hN N) Q
    rwa [sb_apply] at this
  set Δ : ι → Ser (ι ⊕ ι) := fun l => mz p.mz φ' l - subst ζ (vv p.mz φ' l)
  have mb : ∀ x : Ser (ι ⊕ ι), nc (Wb (ρ - 2 * δ)) x ≤ nc (Wb ρ) x := fun x => Wb_mono r4.le (by linarith) x
  have nΔ : ∀ l, nc (Wb (ρ - 2 * δ)) (Δ l) ≤ (k1 p + ENNReal.ofReal (Lr ι δ) * k1 p) * b := fun l => by
    have : Δ l = (mz p.mz φ' l - mz p.mz φ l) - subst ζ (vv p.mz φ' l - vv p.mz φ l) := by rw [subst_sub hz, h.hv]; simp only [Δ]; ring
    rw [this]
    refine (nc_sub _ _).trans ((add_le_add ((mb _).trans (dm l)) ((cz _).trans (mul_le_mul' le_rfl ((Wn_mono r3.le (by linarith) _).trans (dv l))))).trans (le_of_eq (by ring)))
  obtain ⟨η, e0, e1, e2, e3, e4⟩ := imp p hQ (z := ζ) h.z0 d0 r2 (by linarith : δ < ρ) L1 hN (vv p.mz φ') J' hJ' vb' nJ' Δ
    (fun l => by simp only [Δ]; rw [map_sub, mz0 p.mz h0', const_subst h.z0, vv0 p.mz h0', sub_zero]) nΔ
    (by
      calc _ = (k4 p (Lr ι δ) δ * k3 p δ) * b := by unfold k4 k3; ring
        _ ≤ _ := (part q10).trans hs1)
  have E1 : 2 * (Fintype.card ι * (ENNReal.ofReal (Lr ι δ) * p.cJ * ((k1 p + ENNReal.ofReal (Lr ι δ) * k1 p) * b))) = k3 p δ * b := by unfold k3; ring
  rw [E1] at e1 e4
  set ζ' := ζ + η
  have z0' : ∀ i, constantCoeff (ζ' i) = 0 := fun i => by simp only [ζ']; rw [Pi.add_apply, map_add, h.z0, e0, add_zero]
  have hz' := hasSubst_of_constantCoeff_zero z0'
  -- e'
  set gi := fd (Gz p.mz φ)⁻¹
  set gi' := fd (Gz p.mz φ')⁻¹
  have I1 : subst ζ (gam p.mz φ) * subst ζ gi = 1 := by rw [← subst_mul hz, gam_inv p G.h0, subst_one' hz]
  have I2 : subst ζ' (gam p.mz φ') * subst ζ' gi' = 1 := by rw [← subst_mul hz', gam_inv p h0', subst_one' hz']
  set e' := Gz p.mz φ' * subst ζ' gi'
  have fr : IsFr p.mz φ' ζ' e' := ⟨z0', fun l => by rw [e2]; simp only [Δ]; ring, by
    simp only [e']; rw [mul_assoc, mul_comm (subst ζ' gi'), I2, mul_one]⟩
  have ee : e = Gz p.mz φ * subst ζ gi := by rw [← h.he, mul_assoc, I1, mul_one]
  have ne : nc (Wb (ρ - 2 * δ)) e ≤ 3 * ENNReal.ofReal (Lr ι δ) := by
    rw [ee]
    refine (nc_mul hQ _ _).trans (mul_le_mul' ((mb _).trans (Gz_le p hρ.le G.h0 ha G.nφ)) ((cz _).trans ?_))
    exact (mul_le_mul' le_rfl ((nc_fd _ _).trans ((Wb_mono r3.le (by linarith) _).trans (Gzi_le p hρ.le G.h0 ha G.nφ)))).trans_eq (mul_one _)
  have de : nc (Wb (ρ - 2 * δ)) (e' - e) ≤ k5 p δ * b := by
    have id : e' - e = ((Gz p.mz φ' - Gz p.mz φ) - e * (subst ζ' (gam p.mz φ' - gam p.mz φ) + (subst ζ' (gam p.mz φ) - subst ζ (gam p.mz φ)))) * subst ζ' gi' := by
      rw [subst_sub hz']
      have := h.he
      calc e' - e = Gz p.mz φ' * subst ζ' gi' - e * (subst ζ' (gam p.mz φ') * subst ζ' gi') := by rw [I2, mul_one]
        _ = (Gz p.mz φ' - e * subst ζ' (gam p.mz φ')) * subst ζ' gi' := by ring
        _ = _ := by congr 1; rw [← this]; ring
    have w1 : nc (Wb (ρ - 2 * δ)) (subst ζ' gi') ≤ ENNReal.ofReal (Lr ι δ) * tt ι :=
      (e3 _).trans ((mul_le_mul' le_rfl ((nc_fd _ _).trans (Gzi_le p hρ.le h0' hs nφ'))).trans_eq (mul_one _))
    have w2 : nc (Wb (ρ - 2 * δ)) (subst ζ' (gam p.mz φ' - gam p.mz φ)) ≤ ENNReal.ofReal (Lr ι δ) * tt ι * (k1 p * b) :=
      (e3 _).trans (mul_le_mul' le_rfl (by rw [gam, gam, ← fd_sub]; exact (nc_fd _ _).trans dG))
    have w3 := (e4 (gam p.mz φ)).trans (mul_le_mul' le_rfl ((nc_fd _ _).trans (Gz_le p hρ.le G.h0 ha G.nφ)))
    rw [id]
    refine (nc_mul hQ _ _).trans ((mul_le_mul' ((nc_sub _ _).trans (add_le_add ((mb _).trans dG) ((nc_mul hQ _ _).trans (mul_le_mul' ne ((nc_add _ _).trans (add_le_add w2 w3)))))) w1).trans (le_of_eq ?_))
    unfold k5 tt iy; ring
  have ns' : small ζ' e' R ≤ a' := by
    have sp := small_pert (ζ := ζ) (ζ' := ζ') (e := e) (e' := e') (ρ := ρ - 2 * δ) (θ := 1 - δ) r4 (by linarith) (by linarith) (by linarith)
    have rr : R ≤ (ρ - 2 * δ) * (1 - δ) ^ (Fintype.card ι + 3) := by
      have b1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -δ by linarith) (Fintype.card ι + 3)
      rw [← sub_eq_add_neg] at b1; push_cast at b1
      have b' : 1 - (Fintype.card ι + 3) * δ ≤ (1 - δ) ^ (Fintype.card ι + 3) := by linarith
      calc R ≤ (ρ - 2 * δ) * (1 - (Fintype.card ι + 3) * δ) := by
            rw [eR]
            have : (ρ - 2 * δ) * ((Fintype.card ι + 3) * δ) ≤ 1 * ((Fintype.card ι + 3) * δ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left b' r4.le
    refine (small_mono R0.le rr).trans (sp.trans (add_le_add ((small_mono r4.le (by linarith)).trans sz) ?_))
    have sl0 : 0 ≤ sl ι (1 - δ) := by unfold sl; rw [sub_sub_cancel]; positivity
    calc _ ≤ ENNReal.ofReal (sl ι (1 - δ) * δ⁻¹) * (Fintype.card ι * (k3 p δ * b) + k5 p δ * b) := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (inv_anti₀ d0 (by linarith)) sl0)) (add_le_add ?_ de)
          refine (sum_le_sum fun l _ => (?_ : _ ≤ k3 p δ * b)).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
          simp only [ζ']; rw [Pi.add_apply, add_sub_cancel_left]; exact e1 l
      _ = k6 p δ * b := by unfold k6; ring
      _ ≤ _ := part q5
  -- h
  have nH' : ∀ i j, nc (Wb (ρ - 2 * δ)) (hM p.lz (SF F) φ' i j - C (p.H0 i j)) ≤ a' := fun i j => by
    have w0 : ∀ s, constantCoeff (el φ (pl p.lz φ) s) = 0 := by rintro (s | s); exacts [G.h0 s, pl0 p.lz φ G.h0 s]
    have o0 : ∀ s, constantCoeff (el u (pl p.lz u) s) = 0 := by rintro (s | s); exacts [u0 s, pl0 p.lz u u0 s]
    obtain ⟨Y0, Yt⟩ := yi_ne (p := p) d0 r2
    have yn0 : yi p δ ≠ 0 := fun h => Yt (by rw [h, ENNReal.inv_zero])
    have ynt : yi p δ ≠ ⊤ := fun h => Y0 (by rw [h, ENNReal.inv_top])
    have Fb : nc (Wn ρ) (subst (vv p.mz φ) F) ≤ kF p := nc_near G (isW_one hρ.le) G.nF le_rfl (p.a1 ha)
    have lift := (G.lift ρ1 ha d0 (by linarith) F).trans (mul_le_mul' le_rfl Fb)
    have t2 := hat_D w0 hQ (hat_D w0 hQ lift Y0 Yt (Sum.inr j)) (ENNReal.div_ne_zero.mpr ⟨Y0, ENNReal.ofNat_ne_top⟩) (ENNReal.div_ne_top Yt two_ne_zero) (Sum.inl i)
    have x2 : 4 * yi p δ * b * ((yi p δ)⁻¹ / 2 / 2) = b := by
      calc _ = (2 * 2⁻¹) * (2 * 2⁻¹) * (yi p δ * (yi p δ)⁻¹) * b := by rw [div_eq_mul_inv, div_eq_mul_inv, show (4 : ℝ≥0∞) = 2 * 2 by norm_num]; ring
        _ = _ := by rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, ENNReal.mul_inv_cancel yn0 ynt]; simp
    have r := rem_one w0 hQ t2 o0 (x := 4 * yi p δ * b) ((part q8).trans hs1) (by
      rw [x2]; rintro (s | s)
      · exact (mb _).trans (hu s)
      · exact (nc_rot p.ln p.lz _ _).le.trans ((mb _).trans (hu s)))
    rw [← el_pl_add] at r
    have hy2 : ((yi p δ)⁻¹ / 2)⁻¹ = 2 * yi p δ := by
      rw [ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl two_ne_zero), div_eq_mul_inv, inv_inv]
    rw [hy2, inv_inv] at r
    have : hM p.lz (SF F) φ' i j - C (p.H0 i j) = (hM p.lz (SF F) φ i j - C (p.H0 i j)) + (hM p.lz (SF F) φ' i j - hM p.lz (SF F) φ i j) := by ring
    rw [this]
    refine (nc_add _ _).trans (add_le_add ((mb _).trans (G.nH i j)) (r.trans ?_))
    calc _ = k7 p δ * b := by unfold k7; ring
      _ ≤ _ := part q6
  have R2 : R ≤ ρ - 2 * δ := by rw [eR]; linarith
  refine ⟨h0', sm', G.sq, fun i j => ?_, cV', fun i j => ?_, G.cF, fun i => (Wb_mono R0.le (by linarith) _).trans (nφ' i), fun i j => ?_, fun l j => (Wn_mono R0.le Rρ _).trans (nV' l j),
    fun i j => (Wb_mono R0.le R2 _).trans (nH' i j), ⟨ζ', e', fr, ns'⟩, (Wn_mono R0.le Rρ _).trans nF'⟩
  · simp only [φ']; rw [Pi.add_apply, map_add, map_add, G.cZ, ((o3 i).D j).const (n := 1), map_zero, map_zero, add_zero]
  · rw [← G.cH i j, hM, hM, const_subst (by rintro (s | s); exacts [h0' s, pl0 p.lz φ' h0' s]), const_subst (by rintro (s | s); exacts [G.h0 s, pl0 p.lz φ G.h0 s])]
  · have : D j (φ' i) - C (p.Z0 i j) = (D j (φ i) - C (p.Z0 i j)) + D j (u i) := by simp only [φ']; rw [Pi.add_apply, map_add]; ring
    rw [this]
    refine (nc_add _ _).trans (add_le_add ((Wb_mono R0.le (by linarith) _).trans (G.nZ i j)) ((Wb_mono R0.le Rρ _).trans ((D_ball r3.le hρ y0 hy j _).trans ((mul_le_mul' le_rfl (hu i)).trans (part q3)))))
end Treschev.N
#print axioms Treschev.N.persist
#print axioms Treschev.N.f4_big
