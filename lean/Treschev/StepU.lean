import Treschev.Angle
set_option linter.deprecated false

/-! The Newton step: correction of the conjugacy. One difference equation, and the gauge which preserves m(x,x) = x. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-- z∂_z + w∂_w -/
noncomputable def Eu (F : DS) : DS := zz * dz F + ww * dw F

variable {lam : ℂ}

/-- **Lemma 4.4.** From one solution V of the difference equation we get a symmetric u and an exact formula for Lu + F.
Here o' is the inverse of the averaged Wronskian. -/
theorem u_algebra (hl : lam ≠ 0) {a b h B F Fz Fw V o' : DS}
    (chainz : Fz = K lam⁻¹ * (rot lam⁻¹ h * rot lam⁻¹ a) + B * a + K lam * (h * rot lam a))
    (chainw : Fw = K lam * (rot lam⁻¹ h * rot lam⁻¹ b) + B * b + K lam⁻¹ * (h * rot lam b))
    (sa : sw a = b) (sF : sw F = F) (sO : sw o' = o') (rO : rot lam o' = o')
    (hV : rot lam V - K lam * V = K lam * (b * F * o')) :
    sw (a * V + b * (sw V + a * F * o')) = a * V + b * (sw V + a * F * o') ∧
    Lop lam h B (a * V + b * (sw V + a * F * o')) + F = Fz * V + Fw * (sw V + a * F * o') + (1 - Wr lam h a b * o') * F := by
  have sb : sw b = a := by rw [← sa, sw_sw]
  have li := inv_ne_zero hl
  have KK : K lam * K lam⁻¹ = 1 := by rw [K_mul, mul_inv_cancel₀ hl, K_one]
  have rO' : rot lam⁻¹ o' = o' := by conv_lhs => rw [← rO, rot_inv hl]
  have h1 : rot lam V = K lam * V + K lam * (b * F * o') := by rw [← hV]; ring
  have h2 : rot lam⁻¹ (sw V) = K lam * sw V + K lam * (a * F * o') := by
    rw [← sw_rot, h1, sw_add, sw_K, sw_K, sw_mul, sw_mul, sb, sF, sO]
  have h3 : V = K lam * rot lam⁻¹ V + K lam * (rot lam⁻¹ b * rot lam⁻¹ F * o') := by
    conv_lhs => rw [← rot_inv hl V, h1, rot_add, rot_mul li, rot_mul li, rot_mul li, rot_mul li, rot_K, rO']
  have h4 : sw V = K lam * rot lam (sw V) + K lam * (rot lam a * rot lam F * o') := by
    have := rot_inv li (sw V)
    rw [inv_inv, h2, rot_add, rot_mul hl, rot_mul hl, rot_mul hl, rot_mul hl, rot_K, rO] at this
    exact this.symm
  have h3' : rot lam⁻¹ V = K lam⁻¹ * V - rot lam⁻¹ b * rot lam⁻¹ F * o' := by
    linear_combination (-K lam⁻¹) * h3 - (rot lam⁻¹ V + rot lam⁻¹ b * rot lam⁻¹ F * o') * KK
  have h4' : rot lam (sw V) = K lam⁻¹ * sw V - rot lam a * rot lam F * o' := by
    linear_combination (-K lam⁻¹) * h4 - (rot lam (sw V) + rot lam a * rot lam F * o') * KK
  constructor
  · rw [sw_add, sw_mul, sw_mul, sw_add, sw_mul, sw_mul, sw_sw, sa, sb, sF, sO]; ring
  · simp only [Lop, rot_add, rot_mul hl, rot_mul li, rO, rO', h1, h2, h3', h4']
    rw [chainz, chainw, Wr]; ring

/-- ω - ω⁻ = χ_z F_w - χ_w F_z -/
theorem wr_diff (hl : lam ≠ 0) {a b h B Fz Fw : DS}
    (chainz : Fz = K lam⁻¹ * (rot lam⁻¹ h * rot lam⁻¹ a) + B * a + K lam * (h * rot lam a))
    (chainw : Fw = K lam * (rot lam⁻¹ h * rot lam⁻¹ b) + B * b + K lam⁻¹ * (h * rot lam b)) :
    Wr lam h a b - rot lam⁻¹ (Wr lam h a b) = a * Fw - b * Fz := by
  have li := inv_ne_zero hl
  have hr := hom_rot li
  have t : rot lam⁻¹ (Wr lam h a b) = rot lam⁻¹ h * (K lam⁻¹ * (rot lam⁻¹ a * b) - K lam * (a * rot lam⁻¹ b)) := by
    simp only [Wr, hr.mul, hr.sub, rot_K, rot_inv hl]
  rw [t, chainz, chainw, Wr]; ring

private theorem Mdiv_nn {γ τ δ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) (hδ : 0 < δ) : 0 ≤ Mdiv γ τ δ := by unfold Mdiv; positivity

/-- An almost invariant function is close to its average. -/
theorem avg_close {γ τ δ r : ℝ} (hl : ‖lam‖ = 1) (hγ : 0 < γ) (hτ : 0 < τ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 < r)
    (hd : Dio lam γ τ) (G : DS) :
    nm (r * Real.exp (-δ)) (G - dg G) ≤ ENNReal.ofReal (Mdiv γ τ δ) * nm r (G - rot lam⁻¹ G) := by
  have od : G - dg G = mult (fun p => if p.1 = p.2 then 0 else (1 - lam ^ ((p.2 : ℤ) - p.1))⁻¹) (G - rot lam⁻¹ G) := by
    refine ext_cf fun p => ?_
    simp only [dg, cf_sub, cf_mult, cf_rot]
    split_ifs with hh
    · simp
    · have ne : (1 : ℂ) - lam ^ ((p.2 : ℤ) - p.1) ≠ 0 := sub_ne_zero.mpr (dio_ne hγ hd _ (by omega)).symm
      rw [inv_zpow', neg_sub]; field_simp; ring
  have M0 := Mdiv_nn hγ hτ hδ
  conv_lhs => rw [od]
  refine mult_bound r _ _ δ _ M0 hr.le fun p => ?_
  split_ifs with hh
  · simp [M0]
  · refine divisor lam γ τ δ hγ hτ hδ hδ1 hd ((p.2 : ℤ) - p.1) _ (by omega) ?_ _ (by rw [← norm_neg, neg_sub])
    rw [abs_le]; push_cast; omega

/-- The difference equation V⁺ - λV = λG. -/
theorem solve_V {γ τ δ r : ℝ} (hl : ‖lam‖ = 1) (hγ : 0 < γ) (hτ : 0 < τ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 < r)
    (hd : Dio lam γ τ) (G : DS) (res : ∀ j : ℕ, cf G (j + 1, j) = 0) :
    ∃ V : DS, rot lam V - K lam * V = K lam * G ∧ nm (r * Real.exp (-δ)) V ≤ ENNReal.ofReal (Mdiv γ τ δ) * nm r G ∧
      (∀ n, Ord n G → Ord n V) ∧ (OddS G → OddS V) := by
  have l0 : lam ≠ 0 := by rintro rfl; simp at hl
  have M0 := Mdiv_nn hγ hτ hδ
  refine ⟨mult (fun p => if p.1 = p.2 + 1 then 0 else (lam ^ ((p.1 : ℤ) - p.2 - 1) - 1)⁻¹) G, ext_cf fun p => ?_,
    mult_bound r _ _ δ _ M0 hr.le fun p => ?_, fun n h => h.mult _, fun h p hp => by rw [cf_mult, h p hp, mul_zero]⟩
  · rw [cf_sub, cf_K_mul, cf_K_mul, cf_rot, cf_mult]
    split_ifs with hh
    · have : p = (p.2 + 1, p.2) := Prod.ext hh rfl
      rw [this, res]; simp
    · have ne : lam ^ ((p.1 : ℤ) - p.2 - 1) - 1 ≠ 0 := sub_ne_zero.mpr (dio_ne hγ hd _ (by omega))
      have e : lam ^ ((p.1 : ℤ) - p.2) = lam * lam ^ ((p.1 : ℤ) - p.2 - 1) := by
        rw [sub_eq_add_neg _ (1 : ℤ), zpow_add₀ l0, zpow_neg_one]; field_simp
      rw [e]; field_simp
  · split_ifs with hh
    · simp [M0]
    · refine divisor lam γ τ δ hγ hτ hδ hδ1 hd ((p.1 : ℤ) - p.2 - 1) _ (by omega) ?_ _ rfl
      rw [abs_le]; push_cast; omega

private theorem Eu_mult (F : DS) : Eu F = mult (fun p => p.1 + p.2) F := ext_cf fun p => by
  have z : cf (zz * dz F) p = p.1 * cf F p := by
    rcases p with ⟨_ | j, k⟩
    · rw [cf_X_mul0]; simp
    · rw [cf_X_mul, dz, cf_ofCf]; push_cast; ring
  rw [Eu, cf_add, z, ww_dw, Dw, cf_mult, cf_mult]; ring
private theorem mm_mult (κ μ : ℂ) (d) (F : DS) : mm κ μ (mult d F) = mult d (mm κ μ F) := ext_cf fun p => by
  simp only [mm, kk, cf_K_mul, cf_add, cf_rot, cf_mult]; ring
private theorem Phi_Eu (F : DS) (N : ℕ) : coeff N (Phi 1 1 (mult (fun p => p.1 + p.2) F)) = N * coeff N (Phi 1 1 F) := by
  rw [coeff_diag, coeff_diag, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [cf_mult, ← HasAntidiagonal.mem_antidiagonal.mp hp]; push_cast; ring
private theorem Phi_add (F G : DS) : Phi 1 1 (F + G) = Phi 1 1 F + Phi 1 1 G := by
  ext N; rw [map_add, coeff_diag, coeff_diag, coeff_diag, ← sum_add_distrib]; exact sum_congr rfl fun p _ => cf_add _ _ _

/-- Series in zw are symmetric, even and invariant under rotations. -/
theorem dg_facts {A : DS} (h : dg A = A) : sw A = A ∧ EvenS A ∧ ∀ ν : ℂ, rot ν A = A := by
  have off : ∀ p : ℕ × ℕ, p.1 ≠ p.2 → cf A p = 0 := fun p hp => by rw [← h, dg, cf_mult, if_neg hp, zero_mul]
  refine ⟨ext_cf fun p => ?_, fun p hp => off p fun e => ?_, fun ν => ext_cf fun p => ?_⟩
  · rw [cf_sw]
    by_cases e : p.1 = p.2
    · congr 1; exact Prod.ext e.symm e
    · rw [off p e, off _ (Ne.symm e)]
  · rw [e] at hp; exact (Nat.not_even_iff_odd.mpr hp) ⟨_, rfl⟩
  · rw [cf_rot]
    by_cases e : p.1 = p.2
    · rw [e]; simp
    · rw [off p e, mul_zero]

private theorem nm_zA (r : ℝ) (g : PowerSeries ℂ) :
    nm r (zz * ofCf fun p => if p.1 = p.2 then -coeff (2 * p.1 + 1) g else 0) ≤ n1 r g := by
  rw [nm_iter, tsum_eq_zero_add' ENNReal.summable]
  simp only [cf_X_mul0, cf_X_mul, enorm_zero, zero_mul, tsum_zero, zero_add]
  refine le_trans (ENNReal.tsum_le_tsum fun j => le_of_eq ?_)
    (ENNReal.tsum_comp_le_tsum_of_injective (f := fun j => 2 * j + 1) (fun a b h => by simp only at h; omega)
      fun N => ‖coeff N g‖ₑ * ENNReal.ofReal r ^ N)
  rw [tsum_eq_single j fun k hk => by rw [cf_ofCf, if_neg (Ne.symm hk), enorm_zero, zero_mul], cf_ofCf, if_pos rfl, enorm_neg]
  congr 2; ring

/-- **The gauge.** For every odd u₀ = O₃ there is a = a(zw) such that u = u₀ + a·(z∂_z + w∂_w)χ satisfies m_u(x,x) = 0. -/
theorem gauge_fix {κ μ : ℂ} (μ0 : μ ≠ 0) {φ u0 : DS} (hn : Phi 1 1 (mm κ μ φ) = X) (o3 : Ord 3 u0) (odd : OddS u0) :
    ∃ A : DS, dg A = A ∧ Ord 2 A ∧ (∀ r, nm r (zz * A) ≤ nm r (mm κ μ u0)) ∧ Phi 1 1 (mm κ μ (u0 + A * Eu φ)) = 0 := by
  set M := mm κ μ u0 with hM
  have oM : Ord 3 M := ((o3.mult _).add (o3.mult _)).K _
  have odM : OddS M := fun p hp => by simp only [hM, mm, kk, cf_K_mul, cf_add, cf_rot, odd p hp]; ring
  set A : DS := ofCf fun p => if p.1 = p.2 then -coeff (2 * p.1 + 1) (Phi 1 1 M) else 0 with hA
  have dA : dg A = A := ext_cf fun p => by simp only [dg, cf_mult, hA, cf_ofCf]; split_ifs <;> simp
  have pA : X * Phi 1 1 A = -Phi 1 1 M := by
    ext N
    rcases N with _ | N
    · rw [map_neg, diag_ord oM 0 (by norm_num)]; simp
    rw [coeff_succ_X_mul, map_neg, coeff_diag]
    rcases Nat.even_or_odd' N with ⟨n, rfl | rfl⟩
    · rw [sum_eq_single (n, n)]
      · simp [hA]
      · intro p hp hne
        rw [HasAntidiagonal.mem_antidiagonal] at hp
        rw [hA, cf_ofCf, if_neg]; intro e; exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
      · intro h; exact (h (HasAntidiagonal.mem_antidiagonal.mpr (by simp only; omega))).elim
    · rw [coeff_diag, sum_eq_zero, sum_eq_zero, neg_zero]
      · intro p hp; rw [HasAntidiagonal.mem_antidiagonal] at hp; exact odM p ⟨n + 1, by omega⟩
      · intro p hp; rw [HasAntidiagonal.mem_antidiagonal] at hp; rw [hA, cf_ofCf, if_neg (by omega)]
  refine ⟨A, dA, fun p hp => ?_, fun r => ?_, ?_⟩
  · rw [hA, cf_ofCf]; split_ifs with e
    · rw [diag_ord oM _ (by omega), neg_zero]
    · rfl
  · exact (nm_zA r _).trans (n1_diag r M)
  · have rA := (dg_facts dA).2.2
    have e : mm κ μ (A * Eu φ) = A * mult (fun p => p.1 + p.2) (mm κ μ φ) := by
      rw [← mm_mult, ← Eu_mult, mm, mm, rot_mul μ0, rot_mul (inv_ne_zero μ0), rA, rA]; ring
    have x : Phi 1 1 (mult (fun p => p.1 + p.2) (mm κ μ φ)) = X := by
      ext N; rw [Phi_Eu, hn, coeff_X]; split_ifs with h <;> simp [h]
    rw [mm_add, Phi_add, e, Phi_mul, x, mul_comm, pA, ← hM, add_neg_cancel]

theorem Mdiv_eq {γ τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) : Mdiv γ τ δ = 3 / γ * τ ^ τ * δ ^ (-τ) := by
  unfold Mdiv; rw [Real.div_rpow hτ.le hδ.le, Real.rpow_neg hδ.le]; ring

/-! ### The correction u -/
private theorem inv_fix {T : DS → DS} (hT : Hom T) {D o' : DS} (h : D * o' = 1) (hD : T D = D) : T o' = o' := by
  have := congrArg T h
  rw [hT.mul, hT.one, hD] at this
  linear_combination o' * this - T o' * h
private theorem even_iff_par {F : DS} : EvenS F ↔ par F = F := by
  refine ⟨fun h => ext_cf fun p => ?_, fun h p hp => ?_⟩
  · rw [par, cf_mult]
    rcases Nat.even_or_odd (p.1 + p.2) with e | o
    · rw [e.neg_one_pow, one_mul]
    · rw [h p o, mul_zero]
  · have := congrArg (fun F => cf F p) h
    simp only [par, cf_mult, hp.neg_one_pow] at this
    have h2 : (2 : ℂ) * cf F p = 0 := by linear_combination -this
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
private theorem OddS.add' {F G : DS} (hF : OddS F) (hG : OddS G) : OddS (F + G) := fun p hp => by rw [cf_add, hF p hp, hG p hp, add_zero]
private theorem OddS.sw' {F : DS} (hF : OddS F) : OddS (sw F) := fun p hp => by
  rw [cf_sw]; exact hF _ (by rwa [Prod.fst_swap, Prod.snd_swap, add_comm])
private theorem bmono {r x y : ℝ} {F : DS} (h : nm r F ≤ ENNReal.ofReal x) (hx : x ≤ y) : nm r F ≤ ENNReal.ofReal y :=
  h.trans (ENNReal.ofReal_le_ofReal hx)

/-- The inverse of the averaged Wronskian. -/
private theorem avg_inv {r : ℝ} {om : DS} {w0 : ℂ} (h0 : w0 ≠ 0) (h : nm r (om - K w0) ≤ ENNReal.ofReal (‖w0‖ / 2)) :
    ∃ o' : DS, dg om * o' = 1 ∧ nm r o' ≤ ENNReal.ofReal (2 / ‖w0‖) := by
  refine exists_inv r (dg om) w0 h0 ?_
  have : dg om - K w0 = dg (om - K w0) := ext_cf fun p => by
    simp only [dg, cf_sub, cf_mult, cf_K]
    by_cases hh : p = (0, 0)
    · subst hh; simp
    · simp [hh]
  rw [this]; exact (nm_dg r _).trans h

/-- Division by the averaged Wronskian preserves the solvability condition. -/
private theorem res_inv {D o' G : DS} (hD : dg D = D) (h : D * o' = 1) (res : ∀ j : ℕ, cf G (j + 1, j) = 0) (j : ℕ) :
    cf (G * o') (j + 1, j) = 0 := by
  have pG : Pi1 G = 0 := ext_cf fun p => by
    simp only [Pi1, cf_mult, cf_zero]
    split_ifs with hh
    · have : p = (p.2 + 1, p.2) := Prod.ext hh rfl
      rw [this, res, mul_zero]
    · rw [zero_mul]
  have q := Pi1_dg D (G * o') hD
  rw [show D * (G * o') = G by linear_combination G * h, pG] at q
  have z : Pi1 (G * o') = 0 := by linear_combination (-o') * q - Pi1 (G * o') * h
  have := congrArg (fun F => cf F (j + 1, j)) z
  simpa [Pi1] using this

/-- The correction before the estimates of the constants: V = V₀ + z·a(zw), V' = σV + χ_z F/ω̄. -/
private theorem u_core {κ μ : ℂ} {γ τ δ r c e1 : ℝ} {φ a b F o' : DS} (hμ : ‖μ‖ = 1) (hγ : 0 < γ) (hτ : 0 < τ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hr : 0 < r) (hd : Dio (μ * μ) γ τ) (hc : 0 ≤ c) (h1 : 0 ≤ e1)
    (ha : dz φ = a) (hb : dw φ = b) (rO : rot (μ * μ) o' = o')
    (odφ : OddS φ) (odF : OddS F) (eO : EvenS o') (oF : Ord 3 F) (hn : Phi 1 1 (mm κ μ φ) = X)
    (res : ∀ j : ℕ, cf (b * F * o') (j + 1, j) = 0)
    (na : nm r a ≤ ENNReal.ofReal 2) (nb : nm r b ≤ ENNReal.ofReal 2) (nF : nm r F ≤ ENNReal.ofReal e1)
    (nO : nm r o' ≤ ENNReal.ofReal c) :
    ∃ V : DS, rot (μ * μ) V - K (μ * μ) * V = K (μ * μ) * (b * F * o') ∧
      nm (r * Real.exp (-δ)) V ≤ ENNReal.ofReal ((1 + 4 * ‖κ‖) * (2 * c * (Mdiv γ τ δ + 1) * e1)) ∧
      nm (r * Real.exp (-δ)) (sw V + a * F * o') ≤ ENNReal.ofReal ((1 + 4 * ‖κ‖) * (2 * c * (Mdiv γ τ δ + 1) * e1)) ∧
      OddS (a * V + b * (sw V + a * F * o')) ∧ Ord 3 (a * V + b * (sw V + a * F * o')) ∧
      Phi 1 1 (mm κ μ (a * V + b * (sw V + a * F * o'))) = 0 := by
  have μ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hl : ‖μ * μ‖ = 1 := by rw [norm_mul, hμ, mul_one]
  have M0 := Mdiv_nn hγ hτ hδ
  have rr : r * Real.exp (-δ) ≤ r := mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.mpr (by linarith))
  have mr : ∀ {F : DS} {x : ℝ}, nm r F ≤ ENNReal.ofReal x → nm (r * Real.exp (-δ)) F ≤ ENNReal.ofReal x :=
    fun h => (nm_mono r rr _).trans h
  have ea : EvenS a := fun p hp => by rw [← ha, dz, cf_ofCf, odφ _ (by simp only; rw [add_right_comm]; exact hp.add_one), mul_zero]
  have eb : EvenS b := fun p hp => by rw [← hb, dw, cf_ofCf, odφ _ (by simp only; rw [← add_assoc]; exact hp.add_one), mul_zero]
  have oφ : Ord 1 φ := fun p hp => odφ p (by rw [show p.1 + p.2 = 0 by omega]; exact Even.zero)
  have od : ∀ {x : DS}, EvenS x → OddS (x * F * o') := fun h => by rw [mul_comm]; exact eO.mul_odd (h.mul_odd odF)
  have o3 : ∀ x : DS, Ord 3 (x * F * o') := fun x => (oF.mull x).mulr o'
  obtain ⟨V0, hV, nV, oV, pV⟩ := solve_V hl hγ hτ hδ hδ1 hr hd (b * F * o') res
  replace oV := oV 3 (o3 b); replace pV := pV (od eb)
  have nG : ∀ {x : DS}, nm r x ≤ ENNReal.ofReal 2 → nm r (x * F * o') ≤ ENNReal.ofReal (2 * e1 * c) := fun h =>
    bmul (bmul h nF (by norm_num)) nO (by positivity)
  set b0 := 2 * c * (Mdiv γ τ δ + 1) * e1 with hb0
  have b00 : 0 ≤ b0 := by positivity
  have nV' : nm (r * Real.exp (-δ)) V0 ≤ ENNReal.ofReal (Mdiv γ τ δ * (2 * e1 * c)) := by
    rw [ENNReal.ofReal_mul M0]; exact nV.trans (mul_le_mul' le_rfl (nG nb))
  have n1' : nm (r * Real.exp (-δ)) V0 ≤ ENNReal.ofReal b0 := bmono nV' (by
    have : 0 ≤ 2 * e1 * c := by positivity
    rw [hb0]; linarith)
  have n2' : nm (r * Real.exp (-δ)) (sw V0 + a * F * o') ≤ ENNReal.ofReal b0 :=
    bmono (badd (by rw [nm_sw]; exact nV') (mr (nG na)) (by positivity) (by positivity)) (le_of_eq (by rw [hb0]; ring))
  set u0 := a * V0 + b * (sw V0 + a * F * o') with hu0
  have nu : nm (r * Real.exp (-δ)) u0 ≤ ENNReal.ofReal (4 * b0) :=
    bmono (badd (bmul (mr na) n1' (by norm_num)) (bmul (mr nb) n2' (by norm_num)) (by positivity) (by positivity))
      (le_of_eq (by ring))
  have ou : Ord 3 u0 := (oV.mull a).add (((hom_sw.ord 3 _ oV).add (o3 a)).mull b)
  have pu : OddS u0 := (ea.mul_odd pV).add' (eb.mul_odd (pV.sw'.add' (od ea)))
  obtain ⟨A, dA, oA, nA, gA⟩ := gauge_fix μ0 hn ou pu
  obtain ⟨sA, eA, rA⟩ := dg_facts dA
  have nA' : nm (r * Real.exp (-δ)) (zz * A) ≤ ENNReal.ofReal (‖κ‖ * (4 * b0)) :=
    (nA _).trans (nm_mm hμ (by positivity) nu)
  have szA : sw (zz * A) = ww * A := by
    have : sw zz = ww := ext_cf fun p => by
      have x := cf_Xpow 1 p.swap; have y := cf_wpow 1 p
      rw [pow_one] at x y
      rw [cf_sw, x, y]; rcases p with ⟨i, j⟩; simp [Prod.ext_iff, and_comm]
    rw [sw_mul, sA, this]
  have rz : rot (μ * μ) zz = K (μ * μ) * zz := ext_cf fun p => by
    have x := cf_Xpow 1 p; rw [pow_one] at x
    rw [cf_rot, cf_K_mul, x]; split_ifs with h
    · rw [h]; simp
    · simp
  have eu : a * (V0 + zz * A) + b * (sw (V0 + zz * A) + a * F * o') = u0 + A * Eu φ := by
    rw [sw_add, szA, Eu, ha, hb, hu0]; ring
  have pE : OddS (Eu φ) := fun p hp => by rw [Eu_mult, cf_mult, odφ p hp, mul_zero]
  have oE : Ord 1 (Eu φ) := by rw [Eu_mult]; exact oφ.mult _
  refine ⟨V0 + zz * A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rot_add, rot_mul (mul_ne_zero μ0 μ0), rA, rz]; linear_combination hV
  · exact bmono (badd n1' nA' b00 (by positivity)) (le_of_eq (by ring))
  · rw [sw_add, show sw V0 + sw (zz * A) + a * F * o' = (sw V0 + a * F * o') + sw (zz * A) by ring]
    exact bmono (badd n2' (by rw [nm_sw]; exact nA') b00 (by positivity)) (le_of_eq (by ring))
  · rw [eu]; exact pu.add' (eA.mul_odd pE)
  · rw [eu]; exact ou.add (oA.mul oE)
  · rw [eu]; exact gA

/-- **Correction of the conjugacy.** -/
theorem u_step (θ γ τ : ℝ) (hθ : Real.cos (θ / 2) ≠ 0) (hγ : 0 < γ) (hτ : 0 < τ) (hd : Dio (mu θ * mu θ) γ τ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : PowerSeries ℂ) (φ : DS) (r δ e1 e2 : ℝ), 0 < r → 0 < δ → δ ≤ 1 →
      Sym φ → OddS φ → Phi 1 1 (mm (ka θ) (mu θ) φ) = X → EvenQ q →
      (∀ j, 1 ≤ j → cf (Sf (ka θ) (mu θ) q φ) (j, j) = 0) →
      nm r (dz φ - 1) ≤ ENNReal.ofReal 1 → nm r (dw φ - 1) ≤ ENNReal.ofReal 1 →
      nm r (Wr (mu θ * mu θ) (hh (ka θ) (mu θ) q φ) (dz φ) (dw φ) - K (om0 θ)) ≤ ENNReal.ofReal (‖om0 θ‖ / 2) →
      0 ≤ e1 → 0 ≤ e2 → Ord 3 (EE (ka θ) (mu θ) q φ) →
      nm r (EE (ka θ) (mu θ) q φ) ≤ ENNReal.ofReal e1 →
      nm (r * Real.exp (-δ)) (dz (EE (ka θ) (mu θ) q φ)) ≤ ENNReal.ofReal e2 →
      ∃ u : DS, Sym u ∧ OddS u ∧ Ord 3 u ∧ Phi 1 1 (mm (ka θ) (mu θ) u) = 0 ∧
        nm (r * Real.exp (-δ)) u ≤ ENNReal.ofReal (C * δ ^ (-τ) * e1) ∧
        nm (r * Real.exp (-δ) * Real.exp (-δ))
          (Lop (mu θ * mu θ) (hh (ka θ) (mu θ) q φ) (BB (ka θ) (mu θ) q φ) u + EE (ka θ) (mu θ) q φ) ≤
          ENNReal.ofReal (C * δ ^ (-τ) * e1 * e2) := by
  have w0 := om0_ne hθ hγ hd
  set c := 2 / ‖om0 θ‖ with hc
  set m := 3 / γ * τ ^ τ with hm
  have c0 : 0 ≤ c := by positivity
  have m0 : 0 ≤ m := by positivity
  set k := ‖ka θ‖
  have k0 : 0 ≤ k := norm_nonneg _
  refine ⟨1 + 8 * (1 + 4 * k) * c * (m + 1), by linarith [show 0 ≤ 8 * (1 + 4 * k) * c * (m + 1) by positivity], ?_⟩
  intro q φ r δ e1 e2 hr hδ hδ1 sy od hn hq av na nb nw h1 h2 oF nF nFz
  have μ1 : ‖mu θ‖ = 1 := mu_norm
  have μ0 : mu θ ≠ 0 := mu_ne
  have hl : ‖mu θ * mu θ‖ = 1 := by rw [norm_mul, μ1, mul_one]
  have l0 := mul_ne_zero μ0 μ0
  have oφ : Ord 1 φ := fun p hp => od p (by rw [show p.1 + p.2 = 0 by omega]; exact Even.zero)
  have sφ : sw φ = φ := ext_cf fun p => by rw [cf_sw]; exact sy p
  have cz := chainz (κ := ka θ) (q := q) μ0 oφ
  have cw := chainw (κ := ka θ) (q := q) μ0 oφ
  have sF := sw_E (κ := ka θ) (μ := mu θ) (q := q) oφ sφ
  have pF := even_of_par (par_all (κ := ka θ) (μ := mu θ) oφ (par_of_odd od) hq).1
  have res := res_of_average (κ := ka θ) (q := q) μ0 oφ av
  have sa : sw (dz φ) = dw φ := by rw [dz_sw, sw_sw, sφ]
  have sFz : dw (EE (ka θ) (mu θ) q φ) = sw (dz (EE (ka θ) (mu θ) q φ)) := by rw [dz_sw, sw_sw, sF]
  set F := EE (ka θ) (mu θ) q φ
  set h := hh (ka θ) (mu θ) q φ
  set B := BB (ka θ) (mu θ) q φ
  set lam := mu θ * mu θ
  set om := Wr lam h (dz φ) (dw φ) with hom
  obtain ⟨o', ho, no⟩ := avg_inv w0 nw
  obtain ⟨sD, eD, rD⟩ := dg_facts (dg_dg om)
  have sO := inv_fix hom_sw ho sD
  have rO := inv_fix (hom_rot l0) ho (rD lam)
  have eO := even_iff_par.mpr (inv_fix hom_par ho (even_iff_par.mp eD))
  have two : ∀ {G : DS}, nm r (G - 1) ≤ ENNReal.ofReal 1 → nm r G ≤ ENNReal.ofReal 2 := fun h =>
    bmono (bnear (c := 1) (by rwa [K_one]) zero_le_one) (by rw [norm_one]; norm_num)
  obtain ⟨V, hV, nV, nV', pu, ou, gu⟩ := u_core μ1 hγ hτ hδ hδ1 hr hd c0 h1 rfl rfl rO od pF eO oF hn
    (res_inv (dg_dg om) ho res) (two na) (two nb) nF no
  obtain ⟨su, ex⟩ := u_algebra l0 cz cw sa sF sO rO hV
  set V' := sw V + dz φ * F * o'
  set u := dz φ * V + dw φ * V'
  set r1 := r * Real.exp (-δ)
  have ex1 : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have r1p : 0 < r1 := by positivity
  have rr : r1 ≤ r := mul_le_of_le_one_right hr.le ex1
  have rr2 : r1 * Real.exp (-δ) ≤ r1 := mul_le_of_le_one_right r1p.le ex1
  set D := δ ^ (-τ)
  have D1 : 1 ≤ D := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hM : Mdiv γ τ δ = m * D := Mdiv_eq hτ hδ
  have mD : m * D + 1 ≤ (m + 1) * D := by linarith
  set b0 := (1 + 4 * k) * (2 * c * (Mdiv γ τ δ + 1) * e1) with hb0
  have M0 := Mdiv_nn hγ hτ hδ
  have b00 : 0 ≤ b0 := by positivity
  have hb : b0 ≤ (1 + 4 * k) * (2 * c * ((m + 1) * D) * e1) := by rw [hb0, hM]; gcongr
  have D0 : 0 ≤ D := by linarith
  have De : 0 ≤ D * e1 := by positivity
  refine ⟨u, fun p => by rw [← cf_sw, su], pu, ou, gu, ?_, ?_⟩
  · refine bmono (badd (bmul ((nm_mono r rr _).trans (two na)) nV (by norm_num))
      (bmul ((nm_mono r rr _).trans (two nb)) nV' (by norm_num)) (by positivity) (by positivity)) ?_
    linarith
  · have nFw : nm r1 (dw F) ≤ ENNReal.ofReal e2 := by rw [sFz, nm_sw]; exact nFz
    have nd : nm (r1 * Real.exp (-δ)) (dg om - om) ≤ ENNReal.ofReal (Mdiv γ τ δ * (2 * e2 + 2 * e2)) := by
      rw [← nm_neg, neg_sub, ENNReal.ofReal_mul M0]
      refine (avg_close hl hγ hτ hδ hδ1 r1p hd om).trans (mul_le_mul' le_rfl ?_)
      rw [wr_diff l0 cz cw]
      exact bsub (bmul ((nm_mono r rr _).trans (two na)) nFw (by norm_num))
        (bmul ((nm_mono r rr _).trans (two nb)) nFz (by norm_num)) (by positivity) (by positivity)
    have m2 : ∀ {G : DS} {x : ℝ}, nm r1 G ≤ ENNReal.ofReal x → nm (r1 * Real.exp (-δ)) G ≤ ENNReal.ofReal x :=
      fun h => (nm_mono r1 rr2 _).trans h
    have e : 1 - om * o' = (dg om - om) * o' := by linear_combination -ho
    rw [ex, e]
    refine bmono (badd (badd (bmul (m2 nFz) (m2 nV) h2) (bmul (m2 nFw) (m2 nV') h2) (by positivity) (by positivity))
      (bmul (bmul nd (m2 ((nm_mono r rr _).trans no)) (by positivity)) (m2 ((nm_mono r rr _).trans nF)) (by positivity))
      (by positivity) (by positivity)) ?_
    rw [hM]
    have y1 : e2 * b0 ≤ e2 * ((1 + 4 * k) * (2 * c * ((m + 1) * D) * e1)) := mul_le_mul_of_nonneg_left hb h2
    have y2 : 0 ≤ D * e1 * e2 := by positivity
    have y3 : 0 ≤ c * (D * e1 * e2) := by positivity
    have y4 : 0 ≤ k * (c * (D * e1 * e2)) := by positivity
    have y5 : 0 ≤ m * (k * (c * (D * e1 * e2))) := by positivity
    linarith

end Treschev
