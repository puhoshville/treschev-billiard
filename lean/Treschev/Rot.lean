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

/-- ω = h (λ⁻¹ a b⁺ - λ a⁺ b), where a = χ_z, b = χ_w -/
noncomputable def Wr (lam : ℂ) (h a b : DS) : DS := h * (K lam⁻¹ * (a * rot lam b) - K lam * (rot lam a * b))

end Treschev
