import Treschev.NormDS
set_option linter.deprecated false

/-! Proposition 2, part I: solving the linearised equation in φ, with estimates. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-- F(λz, λ⁻¹w) -/
noncomputable def rot (lam : ℂ) (F : DS) : DS := mult (fun p => lam ^ ((p.1 : ℤ) - p.2)) F
/-- F(w, z) -/
noncomputable def sw (F : DS) : DS := ofCf fun p => cf F p.swap
/-- modes z^{k+1}w^k -/
noncomputable def Pi1 (F : DS) : DS := mult (fun p => if p.1 = p.2 + 1 then 1 else 0) F
/-- modes z^k w^k -/
noncomputable def dg (F : DS) : DS := mult (fun p => if p.1 = p.2 then 1 else 0) F

@[simp] theorem cf_mult (d) (F : DS) (p) : cf (mult d F) p = d p * cf F p := by simp [mult]
@[simp] theorem cf_rot (lam) (F : DS) (p) : cf (rot lam F) p = lam ^ ((p.1 : ℤ) - p.2) * cf F p := by simp [rot]
/-- For λ ≠ 0 this is the substitution z ↦ λz, w ↦ λ⁻¹w of Mathlib. -/
theorem rot_eq_rescale {lam : ℂ} (hl : lam ≠ 0) (F : DS) : rot lam F = MvPowerSeries.rescale ![lam, lam⁻¹] F := by
  refine MvPowerSeries.ext fun n => ?_
  have h := cf_rot lam F (n 0, n 1)
  rw [cf, cf, ix_mk] at h
  rw [h, MvPowerSeries.coeff_rescale, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp [zpow_sub₀ hl, div_eq_mul_inv]
@[simp] theorem cf_sw (F : DS) (p) : cf (sw F) p = cf F p.swap := by simp [sw]
@[simp] theorem cf_neg (F : DS) (p) : cf (-F) p = -cf F p := by simp [cf]

section algebra
variable {lam : ℂ} (hl : lam ≠ 0)
include hl

theorem rot_mul (F G : DS) : rot lam (F * G) = rot lam F * rot lam G := ext_cf fun p => by
  rw [cf_rot, cf_mul, cf_mul, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at ha hb
  rw [cf_rot, cf_rot, ← ha, ← hb,
    show (((a.1 + a.2 : ℕ) : ℤ) - ((b.1 + b.2 : ℕ) : ℤ)) = ((a.1 : ℤ) - b.1) + ((a.2 : ℤ) - b.2) by push_cast; ring,
    zpow_add₀ hl]; ring
theorem rot_inv (F : DS) : rot lam⁻¹ (rot lam F) = F := ext_cf fun p => by
  rw [cf_rot, cf_rot, ← mul_assoc, ← mul_zpow, inv_mul_cancel₀ hl, one_zpow, one_mul]
theorem Pi1_rot_inv (F : DS) : Pi1 (rot lam⁻¹ F) = K lam⁻¹ * Pi1 F := ext_cf fun p => by
  rw [cf_K_mul]; simp only [Pi1, cf_mult, cf_rot]
  split_ifs with h
  · rw [h]; push_cast; rw [show ((p.2 : ℤ) + 1 - p.2) = 1 by ring, zpow_one]; ring
  · simp
omit hl
theorem rot_add (F G : DS) : rot lam (F + G) = rot lam F + rot lam G := ext_cf fun p => by simp; ring
theorem rot_K (c : ℂ) : rot lam (K c) = K c := ext_cf fun p => by
  rw [cf_rot, cf_K]; split_ifs with h
  · subst h; simp
  · simp
theorem rot_one : rot lam 1 = 1 := by rw [← K_one, rot_K]
theorem Pi1_add (F G : DS) : Pi1 (F + G) = Pi1 F + Pi1 G := ext_cf fun p => by simp only [Pi1, cf_mult, cf_add]; ring
theorem Pi1_sub (F G : DS) : Pi1 (F - G) = Pi1 F - Pi1 G := ext_cf fun p => by simp only [Pi1, cf_mult, cf_sub]; ring
theorem Pi1_K (c : ℂ) (F : DS) : Pi1 (K c * F) = K c * Pi1 F := ext_cf fun p => by
  rw [cf_K_mul]; simp only [Pi1, cf_mult, cf_K_mul]; ring
theorem dg_dg (F : DS) : dg (dg F) = dg F := ext_cf fun p => by
  simp only [dg, cf_mult]; split_ifs <;> simp

/-- multiplication by a function of zw commutes with Π -/
theorem Pi1_dg (D A : DS) (hD : dg D = D) : Pi1 (D * A) = D * Pi1 A := ext_cf fun p => by
  have hD' : ∀ a b : ℕ, a ≠ b → cf D (a, b) = 0 := fun a b h => by rw [← hD]; simp [dg, h]
  simp only [Pi1, cf_mult]
  rw [cf_mul, cf_mul, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at ha hb
  by_cases h : a.1 = b.1
  · have : (p.1 = p.2 + 1) ↔ (a.2 = b.2 + 1) := by omega
    simp only [cf_mult, this]; ring
  · rw [hD' _ _ h]; ring

theorem sw_mul (F G : DS) : sw (F * G) = sw F * sw G := ext_cf fun p => by
  rw [cf_sw, cf_mul, cf_mul, Prod.fst_swap, Prod.snd_swap, sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by simp
theorem sw_add (F G : DS) : sw (F + G) = sw F + sw G := ext_cf fun p => by simp
theorem sw_K (c : ℂ) (F : DS) : sw (K c * F) = K c * sw F := ext_cf fun p => by
  rw [cf_sw, cf_K_mul, cf_K_mul, cf_sw]
theorem sw_sw (F : DS) : sw (sw F) = F := ext_cf fun p => by simp
theorem sw_rot (F : DS) : sw (rot lam F) = rot lam⁻¹ (sw F) := ext_cf fun p => by
  simp only [cf_sw, cf_rot, Prod.fst_swap, Prod.snd_swap]
  rw [inv_zpow', neg_sub]
theorem sw_rot' (F : DS) : sw (rot lam⁻¹ F) = rot lam (sw F) := by rw [sw_rot, inv_inv]
end algebra

section norms
variable (r : ℝ)
theorem nm_mult_le (d) (F : DS) (h : ∀ p, ‖d p‖ ≤ 1) : nm r (mult d F) ≤ nm r F :=
  ENNReal.tsum_le_tsum fun p => by
    rw [cf_mult, enorm_mul]
    have : ‖d p‖ₑ ≤ 1 := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (h p)
    calc _ ≤ 1 * ‖cf F p‖ₑ * ENNReal.ofReal r ^ (p.1 + p.2) := by gcongr
      _ = _ := by rw [one_mul]
theorem nm_rot {lam : ℂ} (h : ‖lam‖ = 1) (F : DS) : nm r (rot lam F) ≤ nm r F :=
  nm_mult_le r _ _ fun p => by rw [norm_zpow, h, one_zpow]
theorem nm_Pi1 (F : DS) : nm r (Pi1 F) ≤ nm r F := nm_mult_le r _ _ fun p => by split_ifs <;> simp
theorem nm_dg (F : DS) : nm r (dg F) ≤ nm r F := nm_mult_le r _ _ fun p => by split_ifs <;> simp
theorem nm_sw (F : DS) : nm r (sw F) = nm r F := by
  unfold nm
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun p => ?_
  simp [add_comm]

variable {r}
theorem bmul {F G : DS} {x y : ℝ} (hF : nm r F ≤ ENNReal.ofReal x) (hG : nm r G ≤ ENNReal.ofReal y) (hx : 0 ≤ x) :
    nm r (F * G) ≤ ENNReal.ofReal (x * y) := by
  rw [ENNReal.ofReal_mul hx]; exact (nm_mul r _ _).trans (mul_le_mul' hF hG)
theorem badd {F G : DS} {x y : ℝ} (hF : nm r F ≤ ENNReal.ofReal x) (hG : nm r G ≤ ENNReal.ofReal y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : nm r (F + G) ≤ ENNReal.ofReal (x + y) := by
  rw [ENNReal.ofReal_add hx hy]; exact (nm_add r _ _).trans (add_le_add hF hG)
theorem bsub {F G : DS} {x y : ℝ} (hF : nm r F ≤ ENNReal.ofReal x) (hG : nm r G ≤ ENNReal.ofReal y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : nm r (F - G) ≤ ENNReal.ofReal (x + y) := by
  rw [ENNReal.ofReal_add hx hy]; exact (nm_sub r _ _).trans (add_le_add hF hG)
theorem bK {F : DS} {c : ℂ} {x y : ℝ} (hc : ‖c‖ ≤ x) (hF : nm r F ≤ ENNReal.ofReal y) (hx : 0 ≤ x) :
    nm r (K c * F) ≤ ENNReal.ofReal (x * y) :=
  bmul (by rw [nm_K, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hc) hF hx
theorem bnear {F : DS} {c : ℂ} {x : ℝ} (h : nm r (F - K c) ≤ ENNReal.ofReal x) (hx : 0 ≤ x) :
    nm r F ≤ ENNReal.ofReal (‖c‖ + x) := by
  have : F = K c + (F - K c) := by ring
  rw [this]
  exact badd (by rw [nm_K, ← ofReal_norm]) h (norm_nonneg _) hx
end norms

/-- L u = h⁻u⁻ + B u + h u⁺ -/
noncomputable def Lop (lam : ℂ) (h B u : DS) : DS := rot lam⁻¹ h * rot lam⁻¹ u + B * u + h * rot lam u

/-- Data of one Newton step for φ. a=φ_z, b=φ_w, h=∂₁₂S(φ,φ⁺), Fz=∂_zF, Fw=∂_wF. -/
structure Data (lam : ℂ) (r e1 e2 : ℝ) (h0 w0 : ℂ) (a b h B F Fz Fw : DS) : Prop where
  chainz : Fz = K lam⁻¹ * (rot lam⁻¹ h * rot lam⁻¹ a) + B * a + K lam * (h * rot lam a)
  chainw : Fw = K lam * (rot lam⁻¹ h * rot lam⁻¹ b) + B * b + K lam⁻¹ * (h * rot lam b)
  sa : sw a = b
  sh : sw h = rot lam⁻¹ h
  sB : sw B = B
  sF : sw F = F
  res : ∀ j : ℕ, cf (b * F) (j + 1, j) = 0
  h0n : h0 ≠ 0
  w0n : w0 ≠ 0
  na : nm r (a - K 1) ≤ ENNReal.ofReal (1 / 2)
  nb : nm r (b - K 1) ≤ ENNReal.ofReal (1 / 2)
  nh : nm r (h - K h0) ≤ ENNReal.ofReal (‖h0‖ / 2)
  nw : nm r (h * (K lam⁻¹ * (a * rot lam b) - K lam * (rot lam a * b)) - K w0) ≤ ENNReal.ofReal (‖w0‖ / 2)
  e1p : 0 ≤ e1
  e2p : 0 ≤ e2
  nF : nm r F ≤ ENNReal.ofReal e1
  nFz : nm r Fz ≤ ENNReal.ofReal e2
  nFw : nm r Fw ≤ ENNReal.ofReal e2

/-- **Proposition 2, part I.** Approximate solution of L Δ = -F with a quadratic remainder. -/
theorem inner_step {lam : ℂ} {γ τ δ r e1 e2 : ℝ} {h0 w0 : ℂ} {a b h B F Fz Fw : DS}
    (hl : ‖lam‖ = 1) (hγ : 0 < γ) (hτ : 0 < τ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 < r) (hd : Dio lam γ τ)
    (D : Data lam r e1 e2 h0 w0 a b h B F Fz Fw) :
    ∃ u : DS, sw u = u ∧
      nm (r * Real.exp (-δ) * Real.exp (-δ)) u ≤ ENNReal.ofReal (32 * Mdiv γ τ δ ^ 2 * e1 / ‖h0‖) ∧
      nm (r * Real.exp (-δ) * Real.exp (-δ)) (Lop lam h B u + F) ≤
        ENNReal.ofReal ((16 / ‖h0‖ + 2048 / ‖w0‖) * Mdiv γ τ δ ^ 2 * e1 * e2) ∧
      ∀ n, Ord n F → Ord n u := by
  have l0 : lam ≠ 0 := by rintro rfl; simp at hl
  have li : ‖lam⁻¹‖ = 1 := by rw [norm_inv, hl, inv_one]
  have li0 : lam⁻¹ ≠ 0 := inv_ne_zero l0
  have KK : K lam * K lam⁻¹ = 1 := by rw [K_mul, mul_inv_cancel₀ l0, K_one]
  have hp : 0 < ‖h0‖ := norm_pos_iff.mpr D.h0n
  have wp : 0 < ‖w0‖ := norm_pos_iff.mpr D.w0n
  set M := Mdiv γ τ δ with hMdef
  have M0 : 0 ≤ M := by rw [hMdef]; unfold Mdiv; positivity
  have e10 := D.e1p
  have e20 := D.e2p
  set r1 := r * Real.exp (-δ) with hr1
  have ex1 : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have r1p : 0 < r1 := by positivity
  have r1r : r1 ≤ r := mul_le_of_le_one_right hr.le ex1
  have r2r1 : r1 * Real.exp (-δ) ≤ r1 := mul_le_of_le_one_right r1p.le ex1
  -- inverses
  obtain ⟨a', ha', na'⟩ := exists_inv r a 1 one_ne_zero (by simpa using D.na)
  obtain ⟨h', hh', nh'⟩ := exists_inv r h h0 D.h0n D.nh
  rw [norm_one, div_one] at na'
  have na : nm r a ≤ ENNReal.ofReal (3 / 2) :=
    (bnear D.na (by norm_num)).trans (ENNReal.ofReal_le_ofReal (by rw [norm_one]; norm_num))
  have nb : nm r b ≤ ENNReal.ofReal (3 / 2) :=
    (bnear D.nb (by norm_num)).trans (ENNReal.ofReal_le_ofReal (by rw [norm_one]; norm_num))
  have nh : nm r h ≤ ENNReal.ofReal (3 / 2 * ‖h0‖) :=
    (bnear D.nh (by positivity)).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have ha2 : rot lam a * rot lam a' = 1 := by rw [← rot_mul l0, ha', rot_one]
  -- Wronskian and its average
  set om := h * (K lam⁻¹ * (a * rot lam b) - K lam * (rot lam a * b)) with hom
  obtain ⟨o', ho', no'⟩ := exists_inv r (dg om) w0 D.w0n (by
    have : dg om - K w0 = dg (om - K w0) := ext_cf fun p => by
      simp only [dg, cf_sub, cf_mult, cf_K]
      by_cases hh : p = (0, 0)
      · subst hh; simp
      · simp [hh]
    rw [this]; exact (nm_dg r _).trans D.nw)
  have wr : om - rot lam⁻¹ om = a * Fw - b * Fz := by
    have i1 : ∀ X, rot lam⁻¹ (rot lam X) = X := rot_inv l0
    have t : rot lam⁻¹ om = rot lam⁻¹ h * (K lam⁻¹ * (rot lam⁻¹ a * b) - K lam * (a * rot lam⁻¹ b)) := by
      rw [hom, rot_mul li0]
      congr 1
      have : ∀ X Y : DS, rot lam⁻¹ (X - Y) = rot lam⁻¹ X - rot lam⁻¹ Y := fun X Y => ext_cf fun p => by simp; ring
      rw [this, rot_mul li0, rot_mul li0, rot_mul li0, rot_mul li0, rot_K, rot_K, i1, i1]
    rw [t, D.chainz, D.chainw, hom]; ring
  have od : om - dg om = mult (fun p => if p.1 = p.2 then 0 else (1 - lam ^ ((p.2 : ℤ) - p.1))⁻¹) (a * Fw - b * Fz) := by
    rw [← wr]; refine ext_cf fun p => ?_
    simp only [dg, cf_sub, cf_mult, cf_rot]
    split_ifs with hh
    · simp
    · have s0 : ((p.2 : ℤ) - p.1) ≠ 0 := by omega
      have ne : (1 : ℂ) - lam ^ ((p.2 : ℤ) - p.1) ≠ 0 := by
        have := hd _ s0
        intro h0
        rw [← norm_neg, neg_sub, h0, norm_zero] at this
        have q : (0 : ℝ) < |(((p.2 : ℤ) - p.1 : ℤ) : ℝ)| := abs_pos.mpr (by exact_mod_cast s0)
        have : 0 < γ * |(((p.2 : ℤ) - p.1 : ℤ) : ℝ)| ^ (-τ) := by positivity
        linarith
      rw [inv_zpow', neg_sub]; field_simp; ring
  have nod : nm r1 (om - dg om) ≤ ENNReal.ofReal (M * (3 * e2)) := by
    rw [od, ENNReal.ofReal_mul M0]
    refine (mult_bound r _ _ δ M M0 hr.le fun p => ?_).trans (mul_le_mul' le_rfl ?_)
    · split_ifs with hh
      · simp [M0]
      · refine divisor lam γ τ δ hγ hτ hδ hδ1 hd ((p.2 : ℤ) - p.1) _ (by omega) ?_ _ (by rw [← norm_neg, neg_sub])
        rw [abs_le]; push_cast; omega
    · refine (bsub (bmul na D.nFw (by norm_num)) (bmul nb D.nFz (by norm_num)) (by positivity) (by positivity)).trans
        (ENNReal.ofReal_le_ofReal (by linarith))
  -- outer equation
  set k := mult (fun p => if p.2 = p.1 + 1 then 0 else (1 - lam ^ ((p.2 : ℤ) - p.1 - 1))⁻¹) (-(a * F)) with hk
  have resa : ∀ j : ℕ, cf (a * F) (j, j + 1) = 0 := fun j => by
    have := D.res j
    rw [← D.sa, ← D.sF, ← sw_mul, cf_sw] at this
    exact this
  have ke : k - K lam⁻¹ * rot lam⁻¹ k = -(a * F) := ext_cf fun p => by
    rw [cf_sub, cf_K_mul, cf_rot, hk, cf_mult, cf_neg]
    split_ifs with hh
    · have : p = (p.1, p.1 + 1) := Prod.ext rfl hh
      rw [this, resa]; simp
    · have s0 : ((p.2 : ℤ) - p.1 - 1) ≠ 0 := by omega
      have ne : (1 : ℂ) - lam ^ ((p.2 : ℤ) - p.1 - 1) ≠ 0 := by
        have := hd _ s0
        intro h0
        rw [← norm_neg, neg_sub, h0, norm_zero] at this
        have q : (0 : ℝ) < |(((p.2 : ℤ) - p.1 - 1 : ℤ) : ℝ)| := abs_pos.mpr (by exact_mod_cast s0)
        have : 0 < γ * |(((p.2 : ℤ) - p.1 - 1 : ℤ) : ℝ)| ^ (-τ) := by positivity
        linarith
      have e : lam⁻¹ * lam⁻¹ ^ ((p.1 : ℤ) - p.2) = lam ^ ((p.2 : ℤ) - p.1 - 1) := by
        rw [inv_zpow', neg_sub, sub_eq_add_neg _ (1 : ℤ), zpow_add₀ l0, zpow_neg_one]; ring
      rw [← mul_assoc, e]; field_simp; ring
  have nk : nm r1 k ≤ ENNReal.ofReal (M * (3 / 2 * e1)) := by
    rw [hk, ENNReal.ofReal_mul M0]
    refine (mult_bound r _ _ δ M M0 hr.le fun p => ?_).trans (mul_le_mul' le_rfl ?_)
    · split_ifs with hh
      · simp [M0]
      · refine divisor lam γ τ δ hγ hτ hδ hδ1 hd ((p.2 : ℤ) - p.1 - 1) _ (by omega) ?_ _ (by rw [← norm_neg, neg_sub])
        rw [abs_le]; push_cast; omega
    · rw [nm_neg]; exact bmul na D.nF (by norm_num)
  set t := k * (h' * (a' * rot lam a')) with ht
  have nt : nm r1 t ≤ ENNReal.ofReal (12 * M * e1 / ‖h0‖) := by
    have q1 : nm r1 h' ≤ ENNReal.ofReal (2 / ‖h0‖) := (nm_mono r r1r _).trans nh'
    have q2 : nm r1 a' ≤ ENNReal.ofReal 2 := (nm_mono r r1r _).trans na'
    refine (bmul nk (bmul q1 (bmul q2 ((nm_rot r1 hl _).trans q2) (by norm_num)) (by positivity)) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    field_simp; ring
  -- the obstruction
  have tom : t * om = k * (K lam⁻¹ * (rot lam b * rot lam a') - K lam * (b * a')) := by
    rw [ht, hom]
    linear_combination (k * (K lam⁻¹ * (rot lam b * rot lam a') * (a * a') - K lam * (b * a') * (rot lam a * rot lam a'))) * hh'
      + k * K lam⁻¹ * (rot lam b * rot lam a') * ha' - k * K lam * (b * a') * ha2
  have pto : Pi1 (t * om) = 0 := by
    set c := b * a' with hc
    have c1 : rot lam b * rot lam a' = rot lam c := by rw [hc, rot_mul l0]
    have q1 : Pi1 (k * rot lam c) = K lam * Pi1 (rot lam⁻¹ k * c) := by
      have := Pi1_rot_inv l0 (k * rot lam c)
      rw [rot_mul li0, rot_inv l0] at this
      rw [this, ← mul_assoc, KK, one_mul]
    have q2 : Pi1 (b * F) = 0 := ext_cf fun p => by
      simp only [Pi1, cf_mult, cf_zero]
      split_ifs with hh
      · have : p = (p.2 + 1, p.2) := Prod.ext hh rfl
        rw [this, D.res]; simp
      · simp
    have q3 : c * (k - K lam⁻¹ * rot lam⁻¹ k) = -(b * F) := by
      rw [ke, hc]; linear_combination (-(b * F)) * ha'
    have q4 : Pi1 (c * k) - K lam⁻¹ * Pi1 (rot lam⁻¹ k * c) = 0 := by
      rw [← Pi1_K, ← Pi1_sub]
      have : c * k - K lam⁻¹ * (rot lam⁻¹ k * c) = -(b * F) := by rw [← q3]; ring
      rw [this]
      have n : Pi1 (-(b * F)) = -Pi1 (b * F) := ext_cf fun p => by simp [Pi1]
      rw [n, q2, neg_zero]
    rw [tom, c1, mul_sub, Pi1_sub, show k * (K lam⁻¹ * rot lam c) = K lam⁻¹ * (k * rot lam c) by ring,
      show k * (K lam * c) = K lam * (c * k) by ring, Pi1_K, Pi1_K, q1]
    linear_combination (-K lam) * q4 + (Pi1 (rot lam⁻¹ k * c)) * 0
  set R := Pi1 t with hR
  have oinv : ∀ A, Pi1 (o' * A) = o' * Pi1 A := fun A => by
    have q := Pi1_dg (dg om) (o' * A) (dg_dg om)
    have : dg om * (o' * A) = A := by rw [← mul_assoc, ho', one_mul]
    rw [this] at q
    linear_combination (-o') * q - (Pi1 (o' * A)) * ho'
  have Re : R = Pi1 (o' * (t * (dg om - om))) := by
    have : t = o' * (t * om) + o' * (t * (dg om - om)) := by linear_combination (-t) * ho'
    rw [hR]
    conv_lhs => rw [this]
    rw [Pi1_add, oinv (t * om), pto, mul_zero, zero_add]
  have nR : nm r1 R ≤ ENNReal.ofReal (72 * M ^ 2 * e1 * e2 / (‖h0‖ * ‖w0‖)) := by
    rw [Re]
    have nod' : nm r1 (dg om - om) ≤ ENNReal.ofReal (M * (3 * e2)) := by
      rw [← nm_neg, neg_sub]; exact nod
    refine (nm_Pi1 r1 _).trans ((bmul ((nm_mono r r1r _).trans no') (bmul nt nod' (by positivity)) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
    field_simp; ring
  -- inner equation
  set v := mult (fun p => if p.1 = p.2 + 1 then 0 else (lam ^ ((p.1 : ℤ) - p.2) - lam)⁻¹) t with hv
  have ve : rot lam v - K lam * v = t - R := ext_cf fun p => by
    rw [cf_sub, cf_K_mul, cf_rot, hv, cf_mult, cf_sub, hR]
    simp only [Pi1, cf_mult]
    split_ifs with hh
    · simp
    · have s0 : ((p.1 : ℤ) - p.2 - 1) ≠ 0 := by omega
      have e : lam ^ ((p.1 : ℤ) - p.2) - lam = lam * (lam ^ ((p.1 : ℤ) - p.2 - 1) - 1) := by
        rw [sub_eq_add_neg _ (1 : ℤ), zpow_add₀ l0, zpow_neg_one]; field_simp
      have ne : lam ^ ((p.1 : ℤ) - p.2) - lam ≠ 0 := by
        rw [e]; refine mul_ne_zero l0 fun h0 => ?_
        have := hd _ s0
        rw [h0, norm_zero] at this
        have q : (0 : ℝ) < |(((p.1 : ℤ) - p.2 - 1 : ℤ) : ℝ)| := abs_pos.mpr (by exact_mod_cast s0)
        have : 0 < γ * |(((p.1 : ℤ) - p.2 - 1 : ℤ) : ℝ)| ^ (-τ) := by positivity
        linarith
      field_simp; ring
  set r2 := r1 * Real.exp (-δ) with hr2
  have nv : nm r2 v ≤ ENNReal.ofReal (M * (12 * M * e1 / ‖h0‖)) := by
    rw [hv, ENNReal.ofReal_mul M0]
    refine (mult_bound r1 _ _ δ M M0 r1p.le fun p => ?_).trans (mul_le_mul' le_rfl nt)
    split_ifs with hh
    · simp [M0]
    · refine divisor lam γ τ δ hγ hτ hδ hδ1 hd ((p.1 : ℤ) - p.2 - 1) _ (by omega) ?_ _ ?_
      · rw [abs_le]; push_cast; omega
      · have e : lam ^ ((p.1 : ℤ) - p.2) - lam = lam * (lam ^ ((p.1 : ℤ) - p.2 - 1) - 1) := by
          rw [sub_eq_add_neg _ (1 : ℤ), zpow_add₀ l0, zpow_neg_one]; field_simp
        rw [e, norm_mul, hl, one_mul]
  -- exact remainder
  set ka := h * (a * rot lam a) with hka
  set u0 := a * v with hu0
  have kat : ka * t = k := by
    rw [hka, ht]
    linear_combination (k * (a * a') * (rot lam a * rot lam a')) * hh' + k * (rot lam a * rot lam a') * ha' + k * ha2
  have exact1 : Lop lam h B u0 + F = v * Fz - a' * (ka * R - K lam⁻¹ * rot lam⁻¹ (ka * R)) := by
    have s1 : ka * (rot lam v - K lam * v) = k - ka * R := by rw [ve, mul_sub, kat]
    have s2 : rot lam⁻¹ (ka * (rot lam v - K lam * v)) =
        (rot lam⁻¹ h * (rot lam⁻¹ a * a)) * (v - K lam * rot lam⁻¹ v) := by
      have : ∀ X Y : DS, rot lam⁻¹ (X - Y) = rot lam⁻¹ X - rot lam⁻¹ Y := fun X Y => ext_cf fun p => by simp; ring
      rw [hka, rot_mul li0, rot_mul li0, rot_mul li0, rot_inv l0, this, rot_mul li0, rot_inv l0, rot_K]
    have s3 : rot lam⁻¹ (ka * (rot lam v - K lam * v)) = rot lam⁻¹ k - rot lam⁻¹ (ka * R) := by
      rw [s1]; exact ext_cf fun p => by simp; ring
    have s4 : a * (Lop lam h B u0) = ka * (rot lam v - K lam * v) -
        K lam⁻¹ * rot lam⁻¹ (ka * (rot lam v - K lam * v)) + a * v * Fz := by
      rw [s2, D.chainz, Lop, hu0, rot_mul l0, rot_mul li0, hka]
      linear_combination (-(rot lam⁻¹ h * rot lam⁻¹ a * a * rot lam⁻¹ v)) * KK
    have s5 : a * (Lop lam h B u0 + F) = a * v * Fz - (ka * R - K lam⁻¹ * rot lam⁻¹ (ka * R)) := by
      rw [mul_add, s4, s3, s1]; linear_combination ke
    linear_combination a' * s5 + (v * Fz - (Lop lam h B u0 + F)) * ha'
  have nka : nm r2 (ka * R) ≤ ENNReal.ofReal (243 * M ^ 2 * e1 * e2 / ‖w0‖) := by
    have m2 : ∀ X, nm r2 X ≤ nm r X := fun X => nm_mono r (r2r1.trans r1r) X
    refine (bmul (bmul ((m2 _).trans nh) (bmul ((m2 _).trans na) ((nm_rot r2 hl _).trans ((m2 _).trans na)) (by norm_num))
      (by positivity)) ((nm_mono r1 r2r1 _).trans nR) (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    field_simp; ring
  have nerr : nm r2 (Lop lam h B u0 + F) ≤ ENNReal.ofReal ((16 / ‖h0‖ + 2048 / ‖w0‖) * M ^ 2 * e1 * e2) := by
    have m2 : ∀ X, nm r2 X ≤ nm r X := fun X => nm_mono r (r2r1.trans r1r) X
    rw [exact1]
    have z1 := bmul nv ((m2 _).trans D.nFz) (by positivity)
    have z2 : nm r2 (K lam⁻¹ * rot lam⁻¹ (ka * R)) ≤ ENNReal.ofReal (1 * (243 * M ^ 2 * e1 * e2 / ‖w0‖)) :=
      bK li.le ((nm_rot r2 li _).trans nka) zero_le_one
    have z3 := bmul ((m2 _).trans na') (bsub nka z2 (by positivity) (by positivity)) (by norm_num)
    refine (bsub z1 z3 (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have y1 : 0 ≤ M ^ 2 * e1 * e2 / ‖h0‖ := by positivity
    have y2 : 0 ≤ M ^ 2 * e1 * e2 / ‖w0‖ := by positivity
    calc _ = 12 * (M ^ 2 * e1 * e2 / ‖h0‖) + 972 * (M ^ 2 * e1 * e2 / ‖w0‖) := by ring
      _ ≤ 16 * (M ^ 2 * e1 * e2 / ‖h0‖) + 2048 * (M ^ 2 * e1 * e2 / ‖w0‖) := by linarith
      _ = _ := by ring
  have nu0 : nm r2 u0 ≤ ENNReal.ofReal (32 * M ^ 2 * e1 / ‖h0‖) := by
    refine (bmul ((nm_mono r (r2r1.trans r1r) _).trans na) nv (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
    have y1 : 0 ≤ M ^ 2 * e1 / ‖h0‖ := by positivity
    calc _ = 18 * (M ^ 2 * e1 / ‖h0‖) := by ring
      _ ≤ 32 * (M ^ 2 * e1 / ‖h0‖) := by linarith
      _ = _ := by ring
  have o0 : ∀ n, Ord n F → Ord n u0 := fun n hF => by
    have a0 : Ord n (a * F) := by have := (Ord.zero a).mul hF; rwa [zero_add] at this
    have a1 : Ord n k := fun p hp => by rw [hk, cf_mult, cf_neg, a0 p hp, neg_zero, mul_zero]
    have a2 : Ord n t := by have := a1.mul (Ord.zero (h' * (a' * rot lam a'))); rwa [add_zero] at this
    have a3 : Ord n v := fun p hp => by rw [hv, cf_mult, a2 p hp, mul_zero]
    have := (Ord.zero a).mul a3; rwa [zero_add] at this
  -- symmetrisation
  have half : ‖(1 / 2 : ℂ)‖ ≤ 1 / 2 := by norm_num
  have hh2 : K (1 / 2) + K (1 / 2) = 1 := by rw [← K_one]; exact ext_cf fun p => by simp [cf_K]; split_ifs <;> norm_num
  have Lsw' : ∀ u, sw (Lop lam h B u) = Lop lam h B (sw u) := fun u => by
    unfold Lop
    rw [sw_add, sw_add, sw_mul, sw_mul, sw_mul, sw_rot', sw_rot', sw_rot, D.sB, D.sh]
    have : rot lam (rot lam⁻¹ h) = h := by have := rot_inv li0 h; rwa [inv_inv] at this
    rw [this]; ring
  have Lsw := Lsw' u0
  refine ⟨K (1 / 2) * (u0 + sw u0), ?_, ?_, ?_, fun n hF p hp => ?_⟩
  · rw [sw_K, sw_add, sw_sw, add_comm]
  · refine (bK half (badd nu0 (by rw [nm_sw]; exact nu0) (by positivity) (by positivity)) (by norm_num)).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  · have e : Lop lam h B (K (1 / 2) * (u0 + sw u0)) + F =
        K (1 / 2) * ((Lop lam h B u0 + F) + sw (Lop lam h B u0 + F)) := by
      rw [sw_add, Lsw, D.sF]
      unfold Lop
      rw [rot_mul l0, rot_mul li0, rot_K, rot_K, rot_add, rot_add]
      linear_combination (-F) * hh2
    rw [e]
    have y : 0 ≤ (16 / ‖h0‖ + 2048 / ‖w0‖) * M ^ 2 * e1 * e2 := by positivity
    refine (bK half (badd nerr (by rw [nm_sw]; exact nerr) y y) (by norm_num)).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  · rw [cf_K_mul, cf_add, cf_sw, o0 n hF p hp, o0 n hF p.swap (by simpa [add_comm] using hp), add_zero, mul_zero]

end Treschev
