import Treschev.Comp
set_option linter.deprecated false

/-! The functional equation E(q,φ) as a formal double series; chain rules, symmetries, averages.
q is written in the normalised variable x/(2c₀), κ = 1/(2c₀); μ = e^{iθ/2}, λ = μ². -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-- the cosine series of Mathlib -/
noncomputable def cosc : PowerSeries ℂ := PowerSeries.cos ℂ
/-- the sine series of Mathlib -/
noncomputable def sinc : PowerSeries ℂ := PowerSeries.sin ℂ
theorem coeff_cosc (i : ℕ) : coeff i cosc = (Complex.I ^ i + (-Complex.I) ^ i) / (2 * i.factorial) := by
  rw [cosc, PowerSeries.cos, coeff_mk]
  rcases Nat.even_or_odd i with h | h
  · obtain ⟨k, hk⟩ := id h
    have d : i / 2 = k := by omega
    have e : Complex.I ^ i = (-1) ^ k := by rw [hk, ← two_mul, pow_mul]; simp
    rw [if_pos h, h.neg_pow, e, d, map_div₀, map_pow, map_neg, map_one, map_natCast, ← two_mul, mul_div_mul_left _ _ two_ne_zero]
  · rw [if_neg (Nat.not_even_iff_odd.mpr h), h.neg_pow]; simp
theorem coeff_sinc (i : ℕ) : coeff i sinc = (Complex.I ^ i - (-Complex.I) ^ i) / (2 * Complex.I * i.factorial) := by
  rw [sinc, PowerSeries.sin, coeff_mk]
  rcases Nat.even_or_odd i with h | h
  · rw [if_pos h, h.neg_pow]; simp
  · obtain ⟨k, hk⟩ := id h
    have d : i / 2 = k := by omega
    have e : Complex.I ^ i = (-1) ^ k * Complex.I := by rw [hk, pow_succ, pow_mul]; simp
    rw [if_neg (Nat.not_even_iff_odd.mpr h), h.neg_pow, e, d, map_div₀, map_pow, map_neg, map_one, map_natCast, sub_neg_eq_add, ← two_mul,
      show 2 * ((-1 : ℂ) ^ k * Complex.I) = 2 * Complex.I * (-1) ^ k by ring, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]

theorem dd_cos : dd cosc = -sinc := by
  ext i
  have : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast i.succ_ne_zero
  rw [coeff_dd, map_neg, coeff_cosc, coeff_sinc, Nat.factorial_succ, pow_succ, pow_succ]
  push_cast; field_simp
  linear_combination (Complex.I ^ i - (-Complex.I) ^ i) * Complex.I_sq
theorem dd_sin : dd sinc = cosc := by
  ext i
  have : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast i.succ_ne_zero
  rw [coeff_dd, coeff_cosc, coeff_sinc, Nat.factorial_succ, pow_succ, pow_succ]
  push_cast; field_simp; ring

section defs
variable (κ μ : ℂ) (q : PowerSeries ℂ) (φ : DS)
noncomputable def kk : DS := K (κ / 2)
noncomputable def ll : DS := K (1 / 2)
/-- m/(2c₀) -/
noncomputable def mm : DS := kk κ * (rot μ⁻¹ φ + rot μ φ)
noncomputable def dm : DS := ll * (rot μ⁻¹ φ - rot μ φ)
noncomputable def CC : DS := comp cosc (dm μ φ)
noncomputable def SS : DS := comp sinc (dm μ φ)
noncomputable def QQ (c : PowerSeries ℂ) : DS := comp c (mm κ μ φ)
/-- S(φ,φ⁺), ∂₁S, ∂₂S and the second derivatives, in shifted coordinates. -/
noncomputable def Sf : DS := QQ κ μ φ q * CC μ φ
noncomputable def Ya : DS := kk κ * QQ κ μ φ (dd q) * CC μ φ - ll * QQ κ μ φ q * SS μ φ
noncomputable def Yb : DS := kk κ * QQ κ μ φ (dd q) * CC μ φ + ll * QQ κ μ φ q * SS μ φ
noncomputable def Haa : DS := kk κ * kk κ * QQ κ μ φ (dd (dd q)) * CC μ φ
  - 2 * kk κ * ll * QQ κ μ φ (dd q) * SS μ φ - ll * ll * QQ κ μ φ q * CC μ φ
noncomputable def Hbb : DS := kk κ * kk κ * QQ κ μ φ (dd (dd q)) * CC μ φ
  + 2 * kk κ * ll * QQ κ μ φ (dd q) * SS μ φ - ll * ll * QQ κ μ φ q * CC μ φ
noncomputable def Hab : DS := kk κ * kk κ * QQ κ μ φ (dd (dd q)) * CC μ φ + ll * ll * QQ κ μ φ q * CC μ φ
/-- E(q,φ) = ∂₂S(φ⁻,φ)+∂₁S(φ,φ⁺). -/
noncomputable def EE : DS := rot μ (Ya κ μ q φ) + rot μ⁻¹ (Yb κ μ q φ)
noncomputable def hh : DS := rot μ (Hab κ μ q φ)
noncomputable def BB : DS := rot μ (Haa κ μ q φ) + rot μ⁻¹ (Hbb κ μ q φ)
end defs

/-- A formal derivation. -/
structure Der (T : DS → DS) : Prop where
  add : ∀ F H, T (F + H) = T F + T H
  mul : ∀ F H, T (F * H) = T F * H + F * T H
  K : ∀ c F, T (K c * F) = Treschev.K c * T F
  ord : ∀ n F, Ord (n + 1) F → Ord n (T F)
/-- A formal algebra endomorphism. -/
structure Hom (T : DS → DS) : Prop where
  add : ∀ F H, T (F + H) = T F + T H
  mul : ∀ F H, T (F * H) = T F * T H
  K : ∀ c F, T (K c * F) = Treschev.K c * T F
  one : T 1 = 1
  ord : ∀ n F, Ord n F → Ord n (T F)

theorem Der.sub {T} (h : Der T) (F H) : T (F - H) = T F - T H := by
  have := h.add (F - H) H; rw [sub_add_cancel] at this; rw [this]; ring
theorem Hom.sub {T} (h : Hom T) (F H) : T (F - H) = T F - T H := by
  have := h.add (F - H) H; rw [sub_add_cancel] at this; rw [this]; ring
theorem Hom.neg {T} (h : Hom T) (F) : T (-F) = -T F := by
  have a := h.sub 0 F; have b := h.sub 0 0; simp at b; rw [b] at a; simpa using a

theorem Ord.mult {n} {F : DS} (h : Ord n F) (d) : Ord n (mult d F) := fun p hp => by rw [cf_mult, h p hp, mul_zero]
theorem Ord.K {n} {F : DS} (h : Ord n F) (c) : Ord n (K c * F) := fun p hp => by rw [cf_K_mul, h p hp, mul_zero]

theorem hom_rot {μ : ℂ} (h : μ ≠ 0) : Hom (rot μ) :=
  ⟨rot_add, rot_mul h, fun c F => by rw [rot_mul h, rot_K], rot_one, fun _ _ h => h.mult _⟩
theorem hom_sw : Hom sw := ⟨sw_add, sw_mul, sw_K, by
  refine ext_cf fun p => ?_
  rw [cf_sw, cf_one, cf_one]; rcases p with ⟨a, b⟩; simp only [Prod.swap_prod_mk, Prod.mk.injEq, and_comm],
  fun n F h p hp => by rw [cf_sw]; exact h _ (by simpa [add_comm] using hp)⟩
/-- F(-z,-w) -/
noncomputable def par (F : DS) : DS := mult (fun p => (-1) ^ (p.1 + p.2)) F
theorem hom_par : Hom par := by
  refine ⟨fun F H => ext_cf fun p => by simp only [par, cf_mult, cf_add]; ring, fun F H => ext_cf fun p => ?_,
    fun c F => ext_cf fun p => by simp only [par, cf_mult, cf_K_mul]; ring, ext_cf fun p => ?_, fun _ _ h => h.mult _⟩
  · rw [par, cf_mult, cf_mul, cf_mul, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at ha hb
    rw [par, par, cf_mult, cf_mult, ← ha, ← hb, show a.1 + a.2 + (b.1 + b.2) = (a.1 + b.1) + (a.2 + b.2) by ring, pow_add]; ring
  · rw [par, cf_mult, cf_one]; split_ifs with h
    · subst h; simp
    · simp

/-- w∂_w -/
noncomputable def Dw (F : DS) : DS := mult (fun p => p.2) F
theorem der_Dw : Der Dw := by
  refine ⟨fun F H => ext_cf fun p => by simp only [Dw, cf_mult, cf_add]; ring, fun F H => ext_cf fun p => ?_,
    fun c F => ext_cf fun p => by simp only [Dw, cf_mult, cf_K_mul]; ring, fun n F h => (h.mono (by omega)).mult _⟩
  rw [cf_add, Dw, cf_mult, cf_mul, cf_mul, cf_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hb
  rw [Dw, Dw, cf_mult, cf_mult, ← hb]; push_cast; ring
theorem ww_inj {F H : DS} (h : ww * F = ww * H) : F = H := ext_cf fun p => by
  have := congrArg (fun G => cf G (p.1, p.2 + 1)) h
  simpa only [cf_ww_mul] using this
/-- ∂_w -/
noncomputable def dw (F : DS) : DS := ofCf fun p => ((p.2 : ℂ) + 1) * cf F (p.1, p.2 + 1)
theorem ww_dw (F : DS) : ww * dw F = Dw F := ext_cf fun p => by
  rcases p with ⟨j, _ | k⟩
  · rw [cf_ww_mul0, Dw, cf_mult]; simp
  · rw [cf_ww_mul, dw, cf_ofCf, Dw, cf_mult]; push_cast; ring
theorem der_dw : Der dw := by
  have a := der_Dw
  refine ⟨fun F H => ww_inj ?_, fun F H => ww_inj ?_, fun c F => ww_inj ?_, fun n F h p hp => ?_⟩
  · rw [mul_add, ww_dw, ww_dw, ww_dw, a.add]
  · rw [ww_dw, a.mul, ← ww_dw, ← ww_dw]; ring
  · rw [ww_dw, a.K, ← ww_dw]; ring
  · rw [dw, cf_ofCf, h _ (by simp only; omega), mul_zero]
theorem dz_sw (F : DS) : dz F = sw (dw (sw F)) := ext_cf fun p => by simp [dz, dw]
theorem der_dz : Der dz := by
  have a := der_dw; have b := hom_sw
  refine ⟨fun F H => ?_, fun F H => ?_, fun c F => ?_, fun n F h => ?_⟩
  · simp only [dz_sw, a.add, b.add]
  · simp only [dz_sw, a.mul, b.add, b.mul, sw_sw]
  · simp only [dz_sw, a.K, b.K]
  · rw [dz_sw]; exact b.ord _ _ (a.ord _ _ (b.ord _ _ h))

theorem dw_rot {μ : ℂ} (hμ : μ ≠ 0) (F : DS) : dw (rot μ F) = K μ⁻¹ * rot μ (dw F) := ext_cf fun p => by
  rw [cf_K_mul]; simp only [dw, cf_ofCf, cf_rot]
  rw [show ((p.1 : ℤ) - ((p.2 + 1 : ℕ) : ℤ)) = -1 + ((p.1 : ℤ) - p.2) by push_cast; ring, zpow_add₀ hμ, zpow_neg_one]; ring
theorem dz_rot {μ : ℂ} (hμ : μ ≠ 0) (F : DS) : dz (rot μ F) = K μ * rot μ (dz F) := ext_cf fun p => by
  rw [cf_K_mul]; simp only [dz, cf_ofCf, cf_rot]
  rw [show (((p.1 + 1 : ℕ) : ℤ) - (p.2 : ℤ)) = 1 + ((p.1 : ℤ) - p.2) by push_cast; ring, zpow_add₀ hμ, zpow_one]; ring
theorem Dw_rot (μ : ℂ) (F : DS) : Dw (rot μ F) = rot μ (Dw F) := ext_cf fun p => by
  simp only [Dw, cf_mult, cf_rot]; ring

variable {κ μ : ℂ} {q : PowerSeries ℂ} {φ : DS}

theorem mm_ord (h : Ord 1 φ) : Ord 1 (mm κ μ φ) := ((h.mult _).add (h.mult _)).K _
theorem dm_ord (h : Ord 1 φ) : Ord 1 (dm μ φ) := ((h.mult _).sub (h.mult _)).K _

section chain
variable (hφ : Ord 1 φ) {T : DS → DS} (hT : Der T)
include hφ hT
theorem T_Q (c) : T (QQ κ μ φ c) = QQ κ μ φ (dd c) * (kk κ * (T (rot μ⁻¹ φ) + T (rot μ φ))) := by
  rw [QQ, comp_deriv (mm_ord hφ) T hT.add hT.mul hT.K hT.ord, mm, kk, hT.K, hT.add]; rfl
theorem T_C : T (CC μ φ) = -(SS μ φ * (ll * (T (rot μ⁻¹ φ) - T (rot μ φ)))) := by
  rw [CC, comp_deriv (dm_ord hφ) T hT.add hT.mul hT.K hT.ord, dd_cos, comp_negl (dm_ord hφ), dm, ll, hT.K, hT.sub]
  rw [SS, dm, ll]; ring
theorem T_S : T (SS μ φ) = CC μ φ * (ll * (T (rot μ⁻¹ φ) - T (rot μ φ))) := by
  rw [SS, comp_deriv (dm_ord hφ) T hT.add hT.mul hT.K hT.ord, dd_sin, dm, ll, hT.K, hT.sub]; rfl
theorem chain_S : T (Sf κ μ q φ) = Ya κ μ q φ * T (rot μ⁻¹ φ) + Yb κ μ q φ * T (rot μ φ) := by
  rw [Sf, hT.mul, T_Q hφ hT, T_C hφ hT, Ya, Yb]; ring
theorem chain_a : T (Ya κ μ q φ) = Haa κ μ q φ * T (rot μ⁻¹ φ) + Hab κ μ q φ * T (rot μ φ) := by
  have e : ∀ F, T (kk κ * F) = kk κ * T F := fun F => hT.K _ _
  have e' : ∀ F, T (ll * F) = ll * T F := fun F => hT.K _ _
  rw [Ya, hT.sub, mul_assoc, mul_assoc, e, e', hT.mul, hT.mul, T_Q hφ hT, T_Q hφ hT, T_C hφ hT, T_S hφ hT, Haa, Hab]; ring
theorem chain_b : T (Yb κ μ q φ) = Hab κ μ q φ * T (rot μ⁻¹ φ) + Hbb κ μ q φ * T (rot μ φ) := by
  have e : ∀ F, T (kk κ * F) = kk κ * T F := fun F => hT.K _ _
  have e' : ∀ F, T (ll * F) = ll * T F := fun F => hT.K _ _
  rw [Yb, hT.add, mul_assoc, mul_assoc, e, e', hT.mul, hT.mul, T_Q hφ hT, T_Q hφ hT, T_C hφ hT, T_S hφ hT, Hbb, Hab]; ring
end chain

theorem rot_rot (a b : ℂ) (F : DS) : rot a (rot b F) = rot (a * b) F := ext_cf fun p => by
  rw [cf_rot, cf_rot, cf_rot, mul_zpow]; ring
theorem rot_one' (F : DS) : rot 1 F = F := ext_cf fun p => by rw [cf_rot, one_zpow, one_mul]

/-- ∂_zE = L-type expression in φ_z. -/
theorem chainz (hμ : μ ≠ 0) (hφ : Ord 1 φ) : dz (EE κ μ q φ) =
    K (μ * μ)⁻¹ * (rot (μ * μ)⁻¹ (hh κ μ q φ) * rot (μ * μ)⁻¹ (dz φ)) + BB κ μ q φ * dz φ +
      K (μ * μ) * (hh κ μ q φ * rot (μ * μ) (dz φ)) := by
  have hi := inv_ne_zero hμ
  have e1 : (μ * μ)⁻¹ * μ = μ⁻¹ := by field_simp
  have KK : K μ * K μ⁻¹ = 1 := by rw [K_mul, mul_inv_cancel₀ hμ, K_one]
  rw [EE, der_dz.add, dz_rot hμ, dz_rot hi, chain_a hφ der_dz, chain_b hφ der_dz, dz_rot hμ, dz_rot hi, hh, BB, rot_rot, e1]
  simp only [rot_add, rot_mul hμ, rot_mul hi, rot_K, rot_rot, mul_inv_cancel₀ hμ, inv_mul_cancel₀ hμ, rot_one', ← mul_inv,
    ← K_mul]
  rw [mul_inv, ← K_mul]
  linear_combination ((rot μ (Haa κ μ q φ) + rot μ⁻¹ (Hbb κ μ q φ)) * dz φ) * KK
theorem chainw (hμ : μ ≠ 0) (hφ : Ord 1 φ) : dw (EE κ μ q φ) =
    K (μ * μ) * (rot (μ * μ)⁻¹ (hh κ μ q φ) * rot (μ * μ)⁻¹ (dw φ)) + BB κ μ q φ * dw φ +
      K (μ * μ)⁻¹ * (hh κ μ q φ * rot (μ * μ) (dw φ)) := by
  have hi := inv_ne_zero hμ
  have e1 : (μ * μ)⁻¹ * μ = μ⁻¹ := by field_simp
  have KK : K μ * K μ⁻¹ = 1 := by rw [K_mul, mul_inv_cancel₀ hμ, K_one]
  rw [EE, der_dw.add, dw_rot hμ, dw_rot hi, chain_a hφ der_dw, chain_b hφ der_dw, dw_rot hμ, dw_rot hi, hh, BB, rot_rot, e1]
  simp only [rot_add, rot_mul hμ, rot_mul hi, rot_K, rot_rot, mul_inv_cancel₀ hμ, inv_mul_cancel₀ hμ, rot_one', ← mul_inv,
    ← K_mul, inv_inv]
  rw [mul_inv, ← K_mul]
  linear_combination ((rot μ (Haa κ μ q φ) + rot μ⁻¹ (Hbb κ μ q φ)) * dw φ) * KK

/-! ### Symmetries -/
theorem comp_cos_neg {G : DS} (o : Ord 1 G) : comp cosc (-G) = comp cosc G := ext_cf fun p => by
  rw [cf_comp o.neg1, cf_comp o]
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd i with h | h
  · rw [h.neg_pow]
  · rw [coeff_cosc, h.neg_pow, add_neg_cancel, zero_div, zero_mul, zero_mul]
theorem comp_sin_neg {G : DS} (o : Ord 1 G) : comp sinc (-G) = -comp sinc G := ext_cf fun p => by
  rw [cf_neg]
  rw [cf_comp o.neg1, cf_comp o, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd i with h | h
  · rw [coeff_sinc, h.neg_pow, sub_self, zero_div, zero_mul, zero_mul, neg_zero]
  · rw [h.neg_pow, cf_neg]; ring

theorem hom_comp {T} (hT : Hom T) {G : DS} (hG : Ord 1 G) (c) : T (comp c G) = comp c (T G) :=
  comp_hom hG T hT.add hT.mul hT.K hT.one hT.ord c

section sym
variable (hφ : Ord 1 φ) (hs : sw φ = φ)
include hs
theorem sw_mm : sw (mm κ μ φ) = mm κ μ φ := by
  rw [mm, kk, sw_K, sw_add, sw_rot, sw_rot, hs, inv_inv]; ring
theorem sw_dm : sw (dm μ φ) = -dm μ φ := by
  rw [dm, ll, sw_K, hom_sw.sub, sw_rot, sw_rot, hs, inv_inv]; ring
include hφ
theorem sw_Q (c) : sw (QQ κ μ φ c) = QQ κ μ φ c := by rw [QQ, hom_comp hom_sw (mm_ord hφ), sw_mm hs]
theorem sw_C : sw (CC μ φ) = CC μ φ := by rw [CC, hom_comp hom_sw (dm_ord hφ), sw_dm hs, comp_cos_neg (dm_ord hφ)]
theorem sw_S : sw (SS μ φ) = -SS μ φ := by rw [SS, hom_comp hom_sw (dm_ord hφ), sw_dm hs, comp_sin_neg (dm_ord hφ)]
theorem sw_Ya : sw (Ya κ μ q φ) = Yb κ μ q φ := by
  rw [Ya, hom_sw.sub]; simp only [sw_mul, sw_Q hφ hs, sw_C hφ hs, sw_S hφ hs]
  have : sw (kk κ) = kk κ := by have := sw_K (κ / 2) 1; rw [hom_sw.one, mul_one] at this; exact this
  have t : sw ll = ll := by have := sw_K (1 / 2) 1; rw [hom_sw.one, mul_one] at this; exact this
  rw [this, t, Yb]; ring
theorem sw_H : sw (Haa κ μ q φ) = Hbb κ μ q φ ∧ sw (Hab κ μ q φ) = Hab κ μ q φ := by
  have : sw (kk κ) = kk κ := by have := sw_K (κ / 2) 1; rw [hom_sw.one, mul_one] at this; exact this
  have t : sw ll = ll := by have := sw_K (1 / 2) 1; rw [hom_sw.one, mul_one] at this; exact this
  have two : sw 2 = 2 := by have := hom_sw.add 1 1; rw [hom_sw.one, one_add_one_eq_two] at this; exact this
  constructor
  · rw [Haa, hom_sw.sub, hom_sw.sub]; simp only [sw_mul, sw_Q hφ hs, sw_C hφ hs, sw_S hφ hs, this, t, two]
    rw [Hbb]; ring
  · rw [Hab, sw_add]; simp only [sw_mul, sw_Q hφ hs, sw_C hφ hs, this, t]
theorem sw_E : sw (EE κ μ q φ) = EE κ μ q φ := by
  have a := sw_Ya (κ := κ) (μ := μ) (q := q) hφ hs
  have b : sw (Yb κ μ q φ) = Ya κ μ q φ := by rw [← a, sw_sw]
  rw [EE, sw_add, sw_rot, sw_rot', a, b, add_comm]
theorem sw_h (hμ : μ ≠ 0) : sw (hh κ μ q φ) = rot (μ * μ)⁻¹ (hh κ μ q φ) := by
  rw [hh, sw_rot, (sw_H hφ hs).2, rot_rot]; congr 1; field_simp
theorem sw_B : sw (BB κ μ q φ) = BB κ μ q φ := by
  have a := (sw_H (κ := κ) (μ := μ) (q := q) hφ hs).1
  have b : sw (Hbb κ μ q φ) = Haa κ μ q φ := by rw [← a, sw_sw]
  rw [BB, sw_add, sw_rot, sw_rot', a, b, add_comm]
end sym

/-- q even in the sense of coefficients -/
def EvenQ (q : PowerSeries ℂ) : Prop := ∀ i, Odd i → coeff i q = 0
section parity
variable (hφ : Ord 1 φ) (ho : par φ = -φ) (hq : EvenQ q)
theorem comp_even_neg {G : DS} (o : Ord 1 G) {c} (hc : EvenQ c) : comp c (-G) = comp c G := ext_cf fun p => by
  rw [cf_comp o.neg1, cf_comp o]
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd i with h | h
  · rw [h.neg_pow]
  · rw [hc i h, zero_mul, zero_mul]
theorem comp_odd_neg {G : DS} (o : Ord 1 G) {c : PowerSeries ℂ} (hc : ∀ i, Even i → coeff i c = 0) : comp c (-G) = -comp c G := ext_cf fun p => by
  rw [cf_neg]
  rw [cf_comp o.neg1, cf_comp o, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd i with h | h
  · rw [hc i h, zero_mul, zero_mul, neg_zero]
  · rw [h.neg_pow, cf_neg]; ring
theorem par_rot (μ) (F : DS) : par (rot μ F) = rot μ (par F) := ext_cf fun p => by simp only [par, cf_mult, cf_rot]; ring
include ho in
theorem par_mm : par (mm κ μ φ) = -mm κ μ φ := by
  rw [mm, kk, hom_par.K, hom_par.add, par_rot, par_rot, ho]
  have : ∀ ν, rot ν (-φ) = -rot ν φ := fun ν => ext_cf fun p => by simp
  rw [this, this]; ring
include ho in
theorem par_dm : par (dm μ φ) = -dm μ φ := by
  rw [dm, ll, hom_par.K, hom_par.sub, par_rot, par_rot, ho]
  have : ∀ ν, rot ν (-φ) = -rot ν φ := fun ν => ext_cf fun p => by simp
  rw [this, this]; ring
include hφ ho hq
theorem par_all : par (EE κ μ q φ) = -EE κ μ q φ ∧ par (hh κ μ q φ) = hh κ μ q φ ∧ par (BB κ μ q φ) = BB κ μ q φ := by
  have q0 : par (QQ κ μ φ q) = QQ κ μ φ q := by rw [QQ, hom_comp hom_par (mm_ord hφ), par_mm ho, comp_even_neg (mm_ord hφ) hq]
  have q1 : par (QQ κ μ φ (dd q)) = -QQ κ μ φ (dd q) := by
    rw [QQ, hom_comp hom_par (mm_ord hφ), par_mm ho, comp_odd_neg (mm_ord hφ)]
    intro i hi; rw [coeff_dd, hq _ hi.add_one, zero_mul]
  have q2 : par (QQ κ μ φ (dd (dd q))) = QQ κ μ φ (dd (dd q)) := by
    rw [QQ, hom_comp hom_par (mm_ord hφ), par_mm ho, comp_even_neg (mm_ord hφ)]
    intro i hi; rw [coeff_dd, coeff_dd, hq (i + 1 + 1) (by rw [add_assoc]; exact hi.add_even (by decide)), zero_mul, zero_mul]
  have c : par (CC μ φ) = CC μ φ := by rw [CC, hom_comp hom_par (dm_ord hφ), par_dm ho, comp_cos_neg (dm_ord hφ)]
  have s : par (SS μ φ) = -SS μ φ := by rw [SS, hom_comp hom_par (dm_ord hφ), par_dm ho, comp_sin_neg (dm_ord hφ)]
  have k : par (kk κ) = kk κ := by have := hom_par.K (κ / 2) 1; rw [hom_par.one, mul_one] at this; exact this
  have l : par ll = ll := by have := hom_par.K (1 / 2) 1; rw [hom_par.one, mul_one] at this; exact this
  have two : par 2 = 2 := by have := hom_par.add 1 1; rw [hom_par.one, one_add_one_eq_two] at this; exact this
  have rn : ∀ ν F, rot ν (-F) = -rot ν F := fun ν F => ext_cf fun p => by simp
  refine ⟨?_, ?_, ?_⟩
  · have a : par (Ya κ μ q φ) = -Ya κ μ q φ := by
      rw [Ya, hom_par.sub]; simp only [hom_par.mul, q0, q1, c, s, k, l]; ring
    have b : par (Yb κ μ q φ) = -Yb κ μ q φ := by
      rw [Yb, hom_par.add]; simp only [hom_par.mul, q0, q1, c, s, k, l]; ring
    rw [EE, hom_par.add, par_rot, par_rot, a, b, rn, rn]; ring
  · rw [hh, par_rot, Hab, hom_par.add]; simp only [hom_par.mul, q0, q2, c, k, l]
  · have a : par (Haa κ μ q φ) = Haa κ μ q φ := by
      rw [Haa, hom_par.sub, hom_par.sub]; simp only [hom_par.mul, q0, q1, q2, c, s, k, l, two]; ring
    have b : par (Hbb κ μ q φ) = Hbb κ μ q φ := by
      rw [Hbb, hom_par.sub, hom_par.add]; simp only [hom_par.mul, q0, q1, q2, c, s, k, l, two]; ring
    rw [BB, hom_par.add, par_rot, par_rot, a, b]
end parity

/-! ### Averages -/
theorem diag_rot (μ) (F : DS) (j : ℕ) : cf (rot μ F) (j, j) = cf F (j, j) := by rw [cf_rot]; simp

/-- ⟨E·wφ_w⟩_j = j⟨S⟩_j, exactly. -/
theorem average_E (hμ : μ ≠ 0) (hφ : Ord 1 φ) (j : ℕ) :
    cf (Dw φ * EE κ μ q φ) (j, j) = j * cf (Sf κ μ q φ) (j, j) := by
  have hi := inv_ne_zero hμ
  have s := congrArg (fun F => cf F (j, j)) (chain_S (κ := κ) (μ := μ) (q := q) hφ der_Dw)
  simp only [cf_add] at s
  have e0 : cf (Dw (Sf κ μ q φ)) (j, j) = j * cf (Sf κ μ q φ) (j, j) := by rw [Dw, cf_mult]
  have a : cf (Dw φ * rot μ (Ya κ μ q φ)) (j, j) = cf (Ya κ μ q φ * Dw (rot μ⁻¹ φ)) (j, j) := by
    rw [← diag_rot μ⁻¹, rot_mul hi, rot_rot, inv_mul_cancel₀ hμ, rot_one', Dw_rot, mul_comm]
  have b : cf (Dw φ * rot μ⁻¹ (Yb κ μ q φ)) (j, j) = cf (Yb κ μ q φ * Dw (rot μ φ)) (j, j) := by
    rw [← diag_rot μ, rot_mul hμ, rot_rot, mul_inv_cancel₀ hμ, rot_one', Dw_rot, mul_comm]
  rw [EE, mul_add, cf_add, a, b, ← s, e0]

/-- The solvability condition used in part I. -/
theorem res_of_average (hμ : μ ≠ 0) (hφ : Ord 1 φ) (h : ∀ j, 1 ≤ j → cf (Sf κ μ q φ) (j, j) = 0) (j : ℕ) :
    cf (dw φ * EE κ μ q φ) (j + 1, j) = 0 := by
  rw [← cf_ww_mul, ← mul_assoc, ww_dw, average_E hμ hφ, h _ (by omega), mul_zero]

end Treschev
