import Treschev.N.SmallDiv
import Treschev.N.Hat
import Treschev.N.Fix
/-! # n dimensions: the conjugacy step with bounds, for a general generating function S -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {lam : ι → ℂ} (hn : ∀ i, ‖lam i‖ = 1) (hl : ∀ i, lam i ≠ 0) (S : Ser (ι ⊕ ι)) (φ : ι → Ser (ι ⊕ ι))

/-- a vector as a one-column matrix -/
def col {R : Type*} (u : ι → R) : Matrix ι Unit R := fun i _ => u i
omit [DecidableEq ι] in
theorem Wb_mono {ρ ρ' : ℝ} (h0 : 0 ≤ ρ') (h : ρ' ≤ ρ) (F : Ser (ι ⊕ ι)) : nc (Wb ρ') F ≤ nc (Wb ρ) F :=
  nc_mono (fun _ => ENNReal.ofReal_le_ofReal (W_mono h0 h _)) F

/-- first differential of T at w in the direction ω -/
noncomputable def dT {α κ : Type*} [Fintype κ] (w ω : κ → Ser α) (T : Ser κ) : Ser α := ∑ s, ω s * subst w (D s T)
/-- the second-order remainder of T at w -/
noncomputable def Rm {α κ : Type*} [Fintype κ] (w ω : κ → Ser α) (T : Ser κ) : Ser α := subst (w + ω) T - subst w T - dT w ω T

omit [DecidableEq ι] in
theorem lamv_norm (hn : ∀ i, ‖lam i‖ = 1) (a : ι ⊕ ι) : ‖lamv lam a‖ₑ = 1 := by
  rw [← ofReal_norm]
  rcases a with a | a <;> simp [lamv, hn]

omit [Fintype ι] [DecidableEq ι] in
theorem el_pl_add (u : ι → Ser (ι ⊕ ι)) : el (φ + u) (pl hl (φ + u)) = el φ (pl hl φ) + el u (pl hl u) := by
  funext s; rcases s with s | s
  · rfl
  · exact map_add (rot hl) _ _

section
variable (h0 : ∀ i, constantCoeff (φ i) = 0)
include h0
omit [DecidableEq ι] in
/-- the error through the pair (φ,φ⁺) only -/
theorem err_eq (i : ι) : Err hl S φ i = (rot hl).symm (subst (el φ (pl hl φ)) (D (Sum.inr i) S)) + subst (el φ (pl hl φ)) (D (Sum.inl i) S) := by
  rw [Err, rot_back hl φ h0]
theorem lin_eq (u : ι → Ser (ι ⊕ ι)) (i : ι) : Lin (rot hl) (hM hl S φ) (BM hl S φ) (col u) i () =
    (rot hl).symm (dT (el φ (pl hl φ)) (el u (pl hl u)) (D (Sum.inr i) S)) + dT (el φ (pl hl φ)) (el u (pl hl u)) (D (Sum.inl i) S) := by
  rw [lin_apply hl S φ h0]
  refine congrArg₂ (· + ·) ?_ rfl
  rw [dT, map_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [map_mul, rot_back hl φ h0]
  refine congrArg₂ (· * ·) ?_ rfl
  rcases s with s | s
  · rfl
  · exact ((rot hl).symm_apply_apply (u s)).symm

/-- **Taylor formula for the error.** -/
theorem err_taylor (u : ι → Ser (ι ⊕ ι)) (u0 : ∀ i, constantCoeff (u i) = 0) (i : ι) :
    Err hl S (φ + u) i = Err hl S φ i + Lin (rot hl) (hM hl S φ) (BM hl S φ) (col u) i () +
      ((rot hl).symm (Rm (el φ (pl hl φ)) (el u (pl hl u)) (D (Sum.inr i) S)) + Rm (el φ (pl hl φ)) (el u (pl hl u)) (D (Sum.inl i) S)) := by
  rw [err_eq hl S (φ + u) (fun i => by rw [Pi.add_apply, map_add, h0, u0, add_zero]), err_eq hl S φ h0, lin_eq hl S φ h0, el_pl_add]
  simp only [Rm, map_sub]; abel

include hn in
/-- the Taylor remainder is quadratic in u -/
theorem taylor_bound {ρ : ℝ} (hρ : 0 ≤ ρ) {Y K x : ℝ≥0∞} (Y0 : Y ≠ 0) (Yt : Y ≠ ⊤)
    (hS : nc (Ph (Wb ρ) Y) (hat (el φ (pl hl φ)) S) ≤ K) (u : ι → Ser (ι ⊕ ι)) (u0 : ∀ i, constantCoeff (u i) = 0)
    (hx : x ≤ 1) (hu : ∀ i, nc (Wb ρ) (u i) ≤ x * (Y / 2)) (i : ι) :
    nc (Wb ρ) (Err hl S (φ + u) i - (Err hl S φ i + Lin (rot hl) (hM hl S φ) (BM hl S φ) (col u) i ())) ≤
      2 * (x ^ 2 * (Y⁻¹ * K)) := by
  have w0 : ∀ s, constantCoeff (el φ (pl hl φ) s) = 0 := by rintro (s | s); exacts [h0 s, pl0 hl φ h0 s]
  have o0 : ∀ s, constantCoeff (el u (pl hl u) s) = 0 := by rintro (s | s); exacts [u0 s, pl0 hl u u0 s]
  have ho : ∀ s, nc (Wb ρ) (el u (pl hl u) s) ≤ x * (Y / 2) := by
    rintro (s | s)
    · exact hu s
    · exact (nc_rot hn hl _ (u s)).le.trans (hu s)
  have r : ∀ s, nc (Wb ρ) (Rm (el φ (pl hl φ)) (el u (pl hl u)) (D s S)) ≤ x ^ 2 * (Y⁻¹ * K) := fun s =>
    rem_two w0 (isW_ball hρ) (hat_D w0 (isW_ball hρ) hS Y0 Yt s) o0 hx ho
  rw [err_taylor hl S φ h0 u u0, add_sub_cancel_left, two_mul]
  exact (nc_add _ _).trans (add_le_add ((nc_rot_symm hn hl _ _).le.trans (r _)) (r _))

theorem hM_bound {ρ : ℝ} (hρ : 0 ≤ ρ) {Y K : ℝ≥0∞} (Y0 : Y ≠ 0) (Yt : Y ≠ ⊤)
    (hS : nc (Ph (Wb ρ) Y) (hat (el φ (pl hl φ)) S) ≤ K) (i j : ι) : nc (Wb ρ) (hM hl S φ i j) ≤ (Y / 2)⁻¹ * (Y⁻¹ * K) := by
  have w0 : ∀ s, constantCoeff (el φ (pl hl φ) s) = 0 := by rintro (s | s); exacts [h0 s, pl0 hl φ h0 s]
  have a := hat_D w0 (isW_ball hρ) hS Y0 Yt (Sum.inr j)
  have b := hat_D w0 (isW_ball hρ) a (ENNReal.div_ne_zero.mpr ⟨Y0, ENNReal.ofNat_ne_top⟩) (ENNReal.div_ne_top Yt two_ne_zero) (Sum.inl i)
  exact val_bound w0 (isW_ball hρ) b
end

theorem pr_C (g : ι → ℤ) (c : ℂ) (F : Ser (ι ⊕ ι)) : pr wt g (C c * F) = C c * pr wt g F := by
  ext p; rw [coeff_pr, coeff_C_mul, coeff_C_mul, coeff_pr]; split_ifs <;> simp

section solve
variable (h0 : ∀ i, constantCoeff (φ i) = 0) {g : ℝ} (g0 : 0 ≤ g) {T : ℕ} (hd : Dio lam g T)
  {ρ ρ₁ θ y : ℝ} (r1 : 0 < ρ₁) (hy : 0 < y) (hr : ρ₁ + Fintype.card ι * y ≤ ρ) (t0 : 0 ≤ θ) (t1 : θ < 1)
  {ϵ z c H : ℝ≥0∞} (hE : ∀ i, nc (Wb ρ) (Err hl S φ i) ≤ ϵ) (hZ : ∀ i a, nc (Wb ρ) (D a (φ i)) ≤ z) (hH : ∀ i j, nc (Wb ρ) (hM hl S φ i j) ≤ H)
  {hi : Matrix ι ι (Ser (ι ⊕ ι))} {W Wa : Matrix (ι ⊕ ι) (ι ⊕ ι) (Ser (ι ⊕ ι))}
  (ih : hi * hM hl S φ = 1) (Wl : W * om (rot hl) (hM hl S φ) (ZM φ) (LM lam) = 1) (Wr : om (rot hl) (hM hl S φ) (ZM φ) (LM lam) * W = 1)
  (Al : Wa * avg wt chi (om (rot hl) (hM hl S φ) (ZM φ) (LM lam)) = 1) (Ar : avg wt chi (om (rot hl) (hM hl S φ) (ZM φ) (LM lam)) * Wa = 1)
  (hW : ∀ i j, nc (Wb ρ) (W i j) ≤ c) (hWa : ∀ i j, nc (Wb ρ) (Wa i j) ≤ c)
  (hav : ∀ (a : ι ⊕ ι) (t : ι →₀ ℕ), coeff (jk (t, t)) (∑ i, Err hl S φ i * EF a (φ i)) = 0)

/-- the cost of a small divisor -/
noncomputable def sd (g θ : ℝ) (T : ℕ) : ℝ≥0∞ := ENNReal.ofReal (g * (2 / (1 - θ)) ^ T)
/-- the bound of V -/
noncomputable def bV (ι : Type*) [Fintype ι] (D ϵ z c : ℝ≥0∞) : ℝ≥0∞ := D * (Fintype.card (ι ⊕ ι) * c * (Fintype.card ι * z * ϵ))
/-- the bound of the obstruction -/
noncomputable def bO (ι : Type*) [Fintype ι] (D i ϵ z c : ℝ≥0∞) : ℝ≥0∞ :=
  (Fintype.card (ι ⊕ ι) : ℝ≥0∞) ^ 3 * c ^ 2 * (D * (2 * (Fintype.card ι * z * (i * ϵ))) * (Fintype.card ι * z * ϵ))

include hn h0 g0 hd r1 hy hr t0 t1 hE hZ hH ih Wl Wr Al Ar hW hWa hav in
/-- **Approximate solution of the linearized equation**, with a quadratic defect. -/
theorem lin_solve : ∃ u : ι → Ser (ι ⊕ ι), (∀ i, nc (Wb (ρ₁ * θ ^ T)) (u i) ≤ Fintype.card (ι ⊕ ι) * z * bV ι (sd g θ T) ϵ z c) ∧
    (∀ n, (∀ i, Eqn n (Err hl S φ i) 0) → ∀ i, Eqn n (u i) 0) ∧
    ∀ i, nc (Wb (ρ₁ * θ ^ T)) (Err hl S φ i + Lin (rot hl) (hM hl S φ) (BM hl S φ) (col u) i ()) ≤
      Fintype.card (ι ⊕ ι) * (ENNReal.ofReal y⁻¹ * ϵ) * bV ι (sd g θ T) ϵ z c +
      2 * (Fintype.card (ι ⊕ ι) * (Fintype.card ι * H * z) * bO ι (sd g θ T) (ENNReal.ofReal y⁻¹) ϵ z c) := by
  classical
  set Om := om (rot hl) (hM hl S φ) (ZM φ) (LM lam)
  set G : Matrix (ι ⊕ ι) Unit (Ser (ι ⊕ ι)) := (ZM φ).transpose * EM hl S φ
  set t : Matrix (ι ⊕ ι) Unit (Ser (ι ⊕ ι)) := -(LM lam * (W * G))
  have tp : θ ^ T ≤ 1 := pow_le_one₀ t0 t1.le
  have tp0 : 0 ≤ θ ^ T := pow_nonneg t0 T
  have r2 : ρ₁ ≤ ρ := le_trans (le_add_of_nonneg_right (by positivity)) hr
  have r3 : ρ₁ * θ ^ T ≤ ρ₁ := mul_le_of_le_one_right r1.le tp
  have p1 := isW_ball (ι := ι) r1.le
  have p2 := isW_ball (ι := ι) (ρ := ρ₁ * θ ^ T) (by positivity)
  have m1 : ∀ F : Ser (ι ⊕ ι), nc (Wb ρ₁) F ≤ nc (Wb ρ) F := Wb_mono r1.le r2
  have m2 : ∀ F : Ser (ι ⊕ ι), nc (Wb (ρ₁ * θ ^ T)) F ≤ nc (Wb ρ₁) F := Wb_mono (by positivity) r3
  have nG : ∀ a u, nc (Wb ρ₁) (G a u) ≤ Fintype.card ι * z * ϵ := nc_matmul p1 (fun a i => (m1 _).trans (hZ i a)) fun i _ => (m1 _).trans (hE i)
  have nWG : ∀ a u, nc (Wb ρ₁) ((W * G) a u) ≤ Fintype.card (ι ⊕ ι) * c * (Fintype.card ι * z * ϵ) := nc_matmul p1 (fun a i => (m1 _).trans (hW a i)) nG
  have te : ∀ a u, t a u = C (-lamv lam a) * (W * G) a u := fun a u => by
    simp only [t, LM, Matrix.neg_apply, Matrix.diagonal_mul]; rw [map_neg, neg_mul]
  have ln : ∀ a, ‖-lamv lam a‖ₑ = 1 := fun a => by rw [enorm_neg, lamv_norm hn]
  have nt : ∀ a u, nc (Wb ρ₁) (t a u) ≤ Fintype.card (ι ⊕ ι) * c * (Fintype.card ι * z * ϵ) := fun a u => by
    rw [te]; refine (nc_mul p1 _ _).trans ?_
    rw [nc_C p1, ln, one_mul]; exact nWG a u
  obtain ⟨V, hV, nV, oV0⟩ := solve_coh hn hl g0 hd (ρ := ρ₁) t0 t1 t
  have nV' : ∀ a u, nc (Wb (ρ₁ * θ ^ T)) (V a u) ≤ bV ι (sd g θ T) ϵ z c := fun a u => (nV a u).trans (mul_le_mul' le_rfl (nt a u))
  -- the defect of invariance
  have nDE : ∀ i a, nc (Wb ρ₁) (DEM hl S φ i a) ≤ ENNReal.ofReal y⁻¹ * ϵ := fun i a =>
    (D_ball r1.le (r1.trans_le r2) hy hr a _).trans (mul_le_mul' le_rfl (hE i))
  have nZ1 : ∀ i a, nc (Wb ρ₁) (ZM φ i a) ≤ z := fun i a => (m1 _).trans (hZ i a)
  have nDM : ∀ a b, nc (Wb ρ₁) (((ZM φ).transpose * DEM hl S φ - (DEM hl S φ).transpose * ZM φ) a b) ≤ 2 * (Fintype.card ι * z * (ENNReal.ofReal y⁻¹ * ϵ)) := fun a b => by
    rw [Matrix.sub_apply, two_mul]
    refine (nc_sub _ _).trans (add_le_add (nc_matmul p1 (fun a i => nZ1 i a) nDE a b) ((nc_matmul p1 (fun a i => nDE i a) nZ1 a b).trans (le_of_eq (by ring))))
  have nav := avg_bound hn hl g0 hd (ρ := ρ₁) t0 t1 Om _ (form_invariant hl S φ h0)
  -- no covector resonances
  have hg : ∀ a u, pr wt (-chi a) (G a u) = 0 := fun a u => pr_zero_of_average fun t => by
    rw [← hav a t]; congr 1
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, ZM, EM]
    rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [EF]; ring
  have nO : ∀ a u, nc (Wb (ρ₁ * θ ^ T)) (resv t a u) ≤ bO ι (sd g θ T) (ENNReal.ofReal y⁻¹) ϵ z c := fun a u => by
    rw [resv, te, pr_C]
    refine (nc_mul p2 _ _).trans ?_
    rw [nc_C p2, ln, one_mul]
    exact obstruction_bound p2 Wl Al Ar G hg (fun i j => (m2 _).trans ((m1 _).trans (hW i j))) (fun i j => (m2 _).trans ((m1 _).trans (hWa i j)))
      (fun i j => (nav i j).trans (mul_le_mul' le_rfl (nDM i j))) (fun i j => (m2 _).trans (nG i j)) a u
  have m3 : ∀ F : Ser (ι ⊕ ι), nc (Wb (ρ₁ * θ ^ T)) F ≤ nc (Wb ρ) F := fun F => (m2 F).trans (m1 F)
  refine ⟨fun i => (ZM φ * V) i (), fun i => nc_matmul p2 (fun i a => (m3 _).trans (hZ i a)) nV' i (), fun n hn' i => ?_, fun i => ?_⟩
  · have oG : ∀ a, Eqn n (G a ()) 0 := fun a => by
      have := Eqn.sum (n := n) (s := univ) (f := fun i => ZM φ i a * Err hl S φ i) (g := fun i => ZM φ i a * 0) fun i _ => (Eqn.refl _ _).mul (hn' i)
      simpa [G, Matrix.mul_apply, EM] using this
    have oW : ∀ a, Eqn n ((W * G) a ()) 0 := fun a => by
      have := Eqn.sum (n := n) (s := univ) (f := fun b => W a b * G b ()) (g := fun b => W a b * 0) fun b _ => (Eqn.refl _ _).mul (oG b)
      simpa only [Matrix.mul_apply, mul_zero, sum_const_zero] using this
    have ot : ∀ a, Eqn n (t a ()) 0 := fun a => by
      have := (Eqn.refl n (C (-lamv lam a) : Ser (ι ⊕ ι))).mul (oW a)
      rwa [← te, mul_zero] at this
    have oV : ∀ a, Eqn n (V a ()) 0 := fun a p hp => by
      rw [map_zero]; exact oV0 a () p (by rw [ot a p hp, map_zero])
    have := Eqn.sum (n := n) (s := univ) (f := fun b => ZM φ i b * V b ()) (g := fun b => ZM φ i b * 0) fun b _ => (Eqn.refl _ _).mul (oV b)
    simpa only [Matrix.mul_apply, mul_zero, sum_const_zero] using this
  · have key := congrFun (congrFun (newton_concrete hl S φ h0 ih Wl Wr V (resv t) hV) i) ()
    have e : col (fun i => (ZM φ * V) i ()) = ZM φ * V := rfl
    rw [e, key]
    have nZL : ∀ i a, nc (Wb (ρ₁ * θ ^ T)) ((ZM φ * LiM lam) i a) ≤ z := fun i a => by
      rw [LiM, Matrix.mul_diagonal]
      refine (nc_mul p2 _ _).trans ?_
      rw [nc_C p2, enorm_inv (lamv_ne hl a), lamv_norm hn, inv_one, mul_one]; exact (m3 _).trans (hZ i a)
    have q1 : nc (Wb (ρ₁ * θ ^ T)) (((dn (rot hl) (hM hl S φ)).transpose * dn (rot hl) (ZM φ * LiM lam * resv t)) i ()) ≤
        Fintype.card (ι ⊕ ι) * (Fintype.card ι * H * z) * bO ι (sd g θ T) (ENNReal.ofReal y⁻¹) ϵ z c :=
      (nc_matmul p2 (fun i j => by
          rw [Matrix.transpose_apply, dn, Matrix.map_apply, nc_rot_symm hn hl]; exact (m3 _).trans (hH j i))
        (fun i u => by
          rw [dn, Matrix.map_apply, nc_rot_symm hn hl]; exact nc_matmul p2 nZL nO i u) i ()).trans (le_of_eq (by ring))
    have q2 : nc (Wb (ρ₁ * θ ^ T)) ((hM hl S φ * up (rot hl) (ZM φ) * resv t) i ()) ≤
        Fintype.card (ι ⊕ ι) * (Fintype.card ι * H * z) * bO ι (sd g θ T) (ENNReal.ofReal y⁻¹) ϵ z c :=
      nc_matmul p2 (nc_matmul p2 (fun i j => (m3 _).trans (hH i j)) fun i a => by
        rw [up, Matrix.map_apply, nc_rot hn hl]; exact (m3 _).trans (hZ i a)) nO i ()
    have q3 : nc (Wb (ρ₁ * θ ^ T)) ((DEM hl S φ * V) i ()) ≤ Fintype.card (ι ⊕ ι) * (ENNReal.ofReal y⁻¹ * ϵ) * bV ι (sd g θ T) ϵ z c :=
      nc_matmul p2 (fun i a => (m2 _).trans (nDE i a)) nV' i ()
    have s : Err hl S φ i + (-EM hl S φ + DEM hl S φ * V + ((dn (rot hl) (hM hl S φ)).transpose * dn (rot hl) (ZM φ * LiM lam * resv t) -
        hM hl S φ * up (rot hl) (ZM φ) * resv t)) i () = (DEM hl S φ * V) i () + (((dn (rot hl) (hM hl S φ)).transpose * dn (rot hl) (ZM φ * LiM lam * resv t)) i () -
        (hM hl S φ * up (rot hl) (ZM φ) * resv t) i ()) := by
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
      rw [show EM hl S φ i () = Err hl S φ i from rfl]; abel
    rw [s, two_mul]
    exact (nc_add _ _).trans (add_le_add q3 ((nc_sub _ _).trans (add_le_add q1 q2)))
end solve
end Treschev.N
#print axioms Treschev.N.taylor_bound
#print axioms Treschev.N.lin_solve
