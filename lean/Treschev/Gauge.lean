import Treschev.Leading
set_option linter.deprecated false

/-! The change of variables z → Z, w → W on double series, and uniqueness of q. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-- the coefficient of z^a, a series in w -/
noncomputable def row (a : ℕ) (F : DS) : PowerSeries ℂ := PowerSeries.mk fun b => cf F (a, b)
theorem coeff_row (a b : ℕ) (F : DS) : coeff b (row a F) = cf F (a, b) := coeff_mk _ _
/-- F as a series in z whose coefficients are series in w -/
noncomputable def nest (F : DS) : PowerSeries (PowerSeries ℂ) := PowerSeries.mk fun a => row a F
theorem nest_mul (F G : DS) : nest (F * G) = nest F * nest G := by
  ext a b
  rw [nest, coeff_mk, coeff_row, cf_mul, PowerSeries.coeff_mul, map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [PowerSeries.coeff_mul]
  exact sum_congr rfl fun y _ => by rw [nest, nest, coeff_mk, coeff_mk, coeff_row, coeff_row]
theorem row_add (a : ℕ) (F G : DS) : row a (F + G) = row a F + row a G := by
  ext b; rw [map_add, coeff_row, coeff_row, coeff_row, cf_add]
theorem row_K (a : ℕ) (c : ℂ) (F : DS) : row a (K c * F) = PowerSeries.C c * row a F := by
  ext b; rw [PowerSeries.coeff_C_mul, coeff_row, coeff_row, cf_K_mul]
theorem row_one (a : ℕ) : row a 1 = if a = 0 then 1 else 0 := by
  ext b; rw [coeff_row, cf_one]; split_ifs with h h' h' <;> simp_all [PowerSeries.coeff_one]
theorem row_zz (a : ℕ) : row a zz = if a = 1 then 1 else 0 := by
  ext b
  have := cf_Xpow 1 (a, b); rw [pow_one] at this
  rw [coeff_row, this]; split_ifs with h h' h' <;> simp_all [PowerSeries.coeff_one]
theorem row_ww (a : ℕ) : row a ww = if a = 0 then PowerSeries.X else 0 := by
  ext b
  have := cf_wpow 1 (a, b); rw [pow_one] at this
  rw [coeff_row, this]; split_ifs with h h' h' <;> simp_all [PowerSeries.coeff_X]

noncomputable def TP (Z W : DS) (D : ℕ) (F : DS) : DS := ∑ a ∈ range D, comp (row a F) W * Z ^ a
/-- F(Z,W) -/
noncomputable def gT (Z W F : DS) : DS := ofCf fun p => cf (TP Z W (p.1 + p.2 + 1) F) p

section
variable {Z W : DS} (hZ : Ord 1 Z) (hW : Ord 1 W)
include hZ

theorem gT_part (F : DS) (D : ℕ) : Ord D (gT Z W F - TP Z W D F) := fun p hp => by
  rw [cf_sub, gT, cf_ofCf, TP, TP, cf_sum, cf_sum, sub_eq_zero]
  refine sum_subset (range_subset_range.mpr hp) fun i _ hi => ?_
  exact ((hZ.pow i).mull _) p (by simpa using hi)

theorem gT_uniq (F : DS) {H : DS} (h : ∀ D, Ord D (H - TP Z W D F)) : H = gT Z W F :=
  eq_of_ord fun D => (h D).trans (gT_part hZ F D).symm

include hW
theorem gT_add (F H : DS) : gT Z W (F + H) = gT Z W F + gT Z W H := by
  refine (gT_uniq hZ _ fun D => ?_).symm
  have := (gT_part (W := W) hZ F D).add (gT_part (W := W) hZ H D)
  convert this using 1
  have : TP Z W D (F + H) = TP Z W D F + TP Z W D H := by
    rw [TP, TP, TP, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by rw [row_add, comp_add hW]; ring
  rw [this]; ring

theorem gT_K (c : ℂ) (F : DS) : gT Z W (K c * F) = K c * gT Z W F := by
  refine (gT_uniq hZ _ fun D => ?_).symm
  have := (gT_part (W := W) hZ F D).mull (K c)
  convert this using 1
  rw [mul_sub]; congr 1
  rw [TP, TP, mul_sum]
  exact sum_congr rfl fun a _ => by rw [row_K, comp_smul hW]; ring

theorem gT_one : gT Z W 1 = 1 := by
  refine (gT_uniq hZ _ fun D => ?_).symm
  rcases D with _ | D
  · exact Ord.zero _
  · have z : comp (0 : PowerSeries ℂ) W = 0 := comp_zero hW
    rw [TP, sum_eq_single 0 (fun i _ hi => by rw [row_one, if_neg hi, z, zero_mul]) (by simp),
      row_one, if_pos rfl, comp_one hW, pow_zero, mul_one, sub_self]
    intro p _; simp

theorem gT_mul (F H : DS) : gT Z W (F * H) = gT Z W F * gT Z W H := by
  refine (gT_uniq hZ _ fun D => (((gT_part (W := W) hZ F D).congr_mul (gT_part (W := W) hZ H D))).trans ?_).symm
  let f : PowerSeries ℂ →+* DS :=
    { toFun := fun c => comp c W
      map_one' := comp_one hW
      map_mul' := fun a b => comp_mul hW a b
      map_zero' := comp_zero hW
      map_add' := fun a b => comp_add hW a b }
  have e : ∀ F, TP Z W D F = Polynomial.eval₂ f Z (trunc D (nest F)) := fun F => by
    rw [eval₂_trunc_eq_sum_range, TP]; exact sum_congr rfl fun a _ => by rw [nest, coeff_mk]; rfl
  rw [e, e, e, nest_mul, ← Polynomial.eval₂_mul, ← Polynomial.eval₂_sub]
  obtain ⟨Q, hQ⟩ : Polynomial.X ^ D ∣ trunc D (nest F) * trunc D (nest H) - trunc D (nest F * nest H) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, coeff_trunc, if_pos hd, PowerSeries.coeff_mul, sub_eq_zero]
    refine sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_trunc, coeff_trunc, if_pos (by omega), if_pos (by omega)]
  rw [hQ, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  exact (hZ.pow D).mulr _

theorem term_ord {n : ℕ} {F : DS} (h : Ord n F) (a : ℕ) : Ord n (comp (row a F) W * Z ^ a) := by
  have c : Ord (n - a) (comp (row a F) W) := comp_low (fun b hb => by rw [coeff_row]; exact h (a, b) (by simp only; omega)) hW
  exact (c.mul (hZ.pow a)).mono (by omega)

theorem hom_gT : Hom (gT Z W) := ⟨gT_add hZ hW, gT_mul hZ hW, gT_K hZ hW, gT_one hZ hW, fun n F h => by
  have := (gT_part (W := W) hZ F n).add (Ord.sum (range n) _ fun a _ => term_ord hZ hW h a)
  rwa [TP, sub_add_cancel] at this⟩

theorem gT_rot {ν : ℂ} (hν : ν ≠ 0) (rZ : rot ν Z = K ν * Z) (rW : rot ν W = K ν⁻¹ * W) (F : DS) :
    rot ν (gT Z W F) = gT Z W (rot ν F) := by
  have hr := hom_rot hν
  have Kp : ∀ (c : ℂ) n, K c ^ n = K (c ^ n) := fun c n => by simp [K]
  have rp : ∀ (G : DS) n, rot ν (G ^ n) = rot ν G ^ n := fun G n => by
    induction n with
    | zero => rw [pow_zero, pow_zero, hr.one]
    | succ n ih => rw [pow_succ, pow_succ, hr.mul, ih]
  refine gT_uniq hZ _ fun D => ?_
  have a := (gT_part (W := W) hZ F D).mult (fun p => ν ^ ((p.1 : ℤ) - p.2))
  have e : mult (fun p => ν ^ ((p.1 : ℤ) - p.2)) (gT Z W F - TP Z W D F) = rot ν (gT Z W F) - rot ν (TP Z W D F) := by
    rw [← hr.sub]; rfl
  rw [e] at a
  convert a using 2
  rw [TP, TP]
  have rs : ∀ (s : Finset ℕ) (f : ℕ → DS), rot ν (∑ i ∈ s, f i) = ∑ i ∈ s, rot ν (f i) := fun s f =>
    ext_cf fun p => by rw [cf_rot, cf_sum, cf_sum, mul_sum]; exact sum_congr rfl fun i _ => by rw [cf_rot]
  rw [rs]
  refine sum_congr rfl fun i _ => ?_
  rw [hr.mul, rp, rZ, hom_comp hr hW, rW, mul_pow, Kp]
  have : comp (row i (rot ν F)) W = K (ν ^ i) * comp (row i F) (K ν⁻¹ * W) := ext_cf fun p => by
    rw [cf_K_mul, cf_comp hW, cf_comp (hW.K _), mul_sum]
    refine sum_congr rfl fun b _ => ?_
    have c : coeff b (row i (rot ν F)) = ν ^ ((i : ℤ) - b) * coeff b (row i F) := by rw [coeff_row, coeff_row, cf_rot]
    rw [c, mul_pow, Kp, cf_K_mul, zpow_sub₀ hν, zpow_natCast, zpow_natCast, inv_pow]
    field_simp
  rw [this]; ring

/-- Near-identity changes: Z = z+O_{2k+1}, W = w+O_{2k+1} move O_m by O_{m+2k}. -/
theorem gT_near {k m : ℕ} (dZ : Ord (2 * k + 1) (Z - zz)) (dW : Ord (2 * k + 1) (W - ww)) {F : DS} (hF : Ord m F) :
    Ord (m + 2 * k) (gT Z W F - F) := by
  have oX : Ord 1 zz := fun p hp => by
    have : p = (0, 0) := Prod.ext (by simp only; omega) (by simp only; omega)
    have h0 := cf_X_mul0 1 0; rw [mul_one] at h0; rw [this, h0]
  have ow : Ord 1 ww := fun p hp => by
    have : p = (p.1, 0) := Prod.ext rfl (by simp only; omega)
    have := cf_ww_mul0 1 p.1; rw [mul_one] at this
    rw [show p = (p.1, 0) from Prod.ext rfl (by simp only; omega)]; exact this
  have idF : F = gT zz ww F := by
    refine gT_uniq oX F fun D => fun p hp => ?_
    rw [cf_sub, TP, cf_sum, sub_eq_zero]
    have wp : ∀ (b : ℕ) (r : ℕ × ℕ), cf (ww ^ b) r = if r = (0, b) then 1 else 0 := fun b => by
      induction b with
      | zero => intro r; rw [pow_zero, cf_one]
      | succ b ih =>
        rintro ⟨x, _ | y⟩
        · rw [pow_succ', cf_ww_mul0]; simp
        · rw [pow_succ', cf_ww_mul, ih]; simp
    have t : ∀ a, cf (comp (row a F) ww * zz ^ a) p = if a = p.1 then cf F p else 0 := fun a => by
      have cx : ∀ (H : DS), cf (H * zz ^ a) p = if a ≤ p.1 then cf H (p.1 - a, p.2) else 0 := fun H => by
        obtain ⟨x, y⟩ := p
        simp only
        clear hp
        induction a generalizing x with
        | zero => simp
        | succ a ih =>
          rcases x with _ | x
          · rw [show H * zz ^ (a + 1) = zz * (H * zz ^ a) by ring, cf_X_mul0, if_neg (by omega)]
          · rw [show H * zz ^ (a + 1) = zz * (H * zz ^ a) by ring, cf_X_mul, ih]
            simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]
      have cw : ∀ r : ℕ × ℕ, cf (comp (row a F) ww) r = if r.1 = 0 then cf F (a, r.2) else 0 := fun r => by
        rw [cf_comp ow]
        simp only [wp]
        split_ifs with h0
        · rw [sum_eq_single r.2 (fun b _ hb => by rw [if_neg (by rintro rfl; exact hb rfl), mul_zero])
            (fun hh => absurd (mem_range.mpr (by omega)) hh), if_pos (show r = (0, r.2) from Prod.ext h0 rfl), mul_one, coeff_row]
        · exact sum_eq_zero fun b _ => by rw [if_neg (by rintro rfl; exact h0 rfl), mul_zero]
      rw [cx]
      by_cases h1 : a ≤ p.1
      · rw [if_pos h1, cw]; simp only
        by_cases h2 : a = p.1
        · rw [if_pos (by omega), if_pos h2, h2]
        · rw [if_neg (by omega), if_neg h2]
      · rw [if_neg h1, if_neg (by omega)]
    simp only [t]
    rw [sum_ite_eq' (range D) p.1 (fun _ => cf F p), if_pos (mem_range.mpr (by omega))]
  set N := m + 2 * k
  have pw : ∀ {G H : DS}, Ord 1 G → Ord 1 H → Ord (2 * k + 1) (G - H) → ∀ n, Ord (2 * k + n) (G ^ n - H ^ n) := fun hG hH h n => by
    rcases n with _ | n
    · rw [pow_zero, pow_zero, sub_self]; intro p _; simp
    · exact (Ord.pow_sub hG hH h n).mono (by omega)
  have a1 := gT_part (W := W) hZ F N
  have a2 := gT_part (W := ww) oX F N
  rw [← idF] at a2
  refine (a1.trans ?_).trans a2.symm
  rw [TP, TP, ← sum_sub_distrib]
  refine Ord.sum _ _ fun a _ => ?_
  have c1 : Ord (m - a + 2 * k) (comp (row a F) W - comp (row a F) ww) := fun p hp => by
    rw [cf_sub, cf_comp hW, cf_comp ow, ← sum_sub_distrib]
    refine sum_eq_zero fun b _ => ?_
    by_cases hb : a + b < m
    · have : coeff b (row a F) = 0 := by rw [coeff_row]; exact hF (a, b) hb
      rw [this]; ring
    · have := pw hW ow dW b p (by omega)
      rw [cf_sub, sub_eq_zero] at this; rw [this, sub_self]
  have c2 : Ord (m - a) (comp (row a F) ww) := comp_low (fun b hb => by rw [coeff_row]; exact hF (a, b) (by simp only; omega)) ow
  have e : comp (row a F) W * Z ^ a - comp (row a F) ww * zz ^ a =
      (comp (row a F) W - comp (row a F) ww) * Z ^ a + comp (row a F) ww * (Z ^ a - zz ^ a) := by ring
  rw [e]
  exact ((c1.mul (hZ.pow a)).mono (by omega)).add ((c2.mul (pw hZ oX dZ a)).mono (by omega))
end

/-- E commutes with every algebra endomorphism commuting with the rotations. -/
theorem EE_hom {κ μ : ℂ} {q : PowerSeries ℂ} {φ : DS} {T : DS → DS} (hT : Hom T) (hφ : Ord 1 φ)
    (r1 : ∀ F, T (rot μ F) = rot μ (T F)) (r2 : ∀ F, T (rot μ⁻¹ F) = rot μ⁻¹ (T F)) : T (EE κ μ q φ) = EE κ μ q (T φ) := by
  have k : T (kk κ) = kk κ := by have := hT.K (κ / 2) 1; rw [hT.one, mul_one] at this; exact this
  have l : T ll = ll := by have := hT.K (1 / 2) 1; rw [hT.one, mul_one] at this; exact this
  have em : T (mm κ μ φ) = mm κ μ (T φ) := by rw [mm, hT.mul, k, hT.add, r1, r2, mm]
  have ed : T (dm μ φ) = dm μ (T φ) := by rw [dm, hT.mul, l, hT.sub, r1, r2, dm]
  have eQ : ∀ c, T (QQ κ μ φ c) = QQ κ μ (T φ) c := fun c => by rw [QQ, hom_comp hT (mm_ord hφ), em, QQ]
  have eC : T (CC μ φ) = CC μ (T φ) := by rw [CC, hom_comp hT (dm_ord hφ), ed, CC]
  have eS : T (SS μ φ) = SS μ (T φ) := by rw [SS, hom_comp hT (dm_ord hφ), ed, SS]
  rw [EE, hT.add, r1, r2, Ya, Yb, hT.sub, hT.add]
  simp only [hT.mul, k, l, eQ, eC, eS]
  rfl

/-- The resonant change of variables used in the uniqueness proof. -/
theorem gauge_step {κ μ : ℂ} (μ0 : μ ≠ 0) {q : PowerSeries ℂ} {φ : DS} (h : Nrm φ) (hE : EE κ μ q φ = 0) (k : ℕ) (hk : 1 ≤ k) (β β' : ℂ) :
    ∃ φ', Nrm φ' ∧ EE κ μ q φ' = 0 ∧ Ord (2 * k + 1) (φ' - φ) ∧
      ∀ p : ℕ × ℕ, p.1 + p.2 = 2 * k + 1 →
        cf (φ' - φ) p = if p.1 = p.2 + 1 then β else if p.2 = p.1 + 1 then β' else 0 := by
  -- monomials
  let M : ℕ × ℕ → ℂ → DS := fun r c => ofCf fun p => if p = r then c else 0
  have cM : ∀ r c p, cf (M r c) p = if p = r then c else 0 := fun r c p => by simp only [M, cf_ofCf]
  have oM : ∀ r c, Ord (r.1 + r.2) (M r c) := fun r c p hp => by rw [cM, if_neg]; rintro rfl; omega
  have oX : Ord 1 zz := fun p hp => by
    have : p = (0, 0) := Prod.ext (by simp only; omega) (by simp only; omega)
    have h0 := cf_X_mul0 1 0; rw [mul_one] at h0; rw [this, h0]
  have ow : Ord 1 ww := fun p hp => by
    have := cf_ww_mul0 1 p.1; rw [mul_one] at this
    rw [show p = (p.1, 0) from Prod.ext rfl (by simp only; omega)]; exact this
  set Z : DS := zz + M (k + 1, k) β with hZd
  set W : DS := ww + M (k, k + 1) β' with hWd
  have o1 : Ord (2 * k + 1) (M (k + 1, k) β) := (oM _ _).mono (by simp only; omega)
  have o2 : Ord (2 * k + 1) (M (k, k + 1) β') := (oM _ _).mono (by simp only; omega)
  have hZ : Ord 1 Z := oX.add (o1.mono (by omega))
  have hW : Ord 1 W := ow.add (o2.mono (by omega))
  have rM : ∀ ν : ℂ, ∀ r c, rot ν (M r c) = K (ν ^ ((r.1 : ℤ) - r.2)) * M r c := fun ν r c => ext_cf fun p => by
    rw [cf_rot, cf_K_mul, cM]; split_ifs with hh
    · rw [hh]
    · simp
  have eX : zz = M (1, 0) 1 := ext_cf fun p => by
    have := cf_X_mul 1; have h0 := cf_X_mul0 1; rw [mul_one] at h0
    rcases p with ⟨_ | a, b⟩
    · rw [h0, cM]; simp
    · have t := this a b; rw [mul_one] at t; rw [t, cM, cf_one]; simp
  have ew : ww = M (0, 1) 1 := ext_cf fun p => by
    rcases p with ⟨a, _ | b⟩
    · have := cf_ww_mul0 1 a; rw [mul_one] at this; rw [this, cM]; simp
    · have := cf_ww_mul 1 a b; rw [mul_one] at this; rw [this, cM, cf_one]; simp
  have rZ : ∀ ν : ℂ, ν ≠ 0 → rot ν Z = K ν * Z := fun ν _ => by
    rw [hZd, eX, rot_add, rM, rM]; simp only
    rw [show (((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = 1 by norm_num, show (((k + 1 : ℕ) : ℤ) - (k : ℤ)) = 1 by push_cast; ring, zpow_one]; ring
  have rW : ∀ ν : ℂ, ν ≠ 0 → rot ν W = K ν⁻¹ * W := fun ν _ => by
    rw [hWd, ew, rot_add, rM, rM]; simp only
    rw [show (((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = -1 by norm_num, show ((k : ℤ) - ((k + 1 : ℕ) : ℤ)) = -1 by push_cast; ring, zpow_neg_one]; ring
  have hT := hom_gT hZ hW
  have dZ : Ord (2 * k + 1) (Z - zz) := by rw [hZd, add_sub_cancel_left]; exact o1
  have dW : Ord (2 * k + 1) (W - ww) := by rw [hWd, add_sub_cancel_left]; exact o2
  have mi := inv_ne_zero μ0
  have big := gT_near hZ hW dZ dW h.sub_lin
  have cc : ∀ c : ℂ, comp (PowerSeries.C c) W = K c := fun c => by
    have := comp_smul hW c 1; rw [mul_one, comp_one hW, mul_one] at this; exact this
  have c0 : comp (0 : PowerSeries ℂ) W = 0 := comp_zero hW
  have TX : gT Z W zz = Z := by
    refine (gT_uniq hZ _ fun D => ?_).symm
    rcases Nat.lt_or_ge 1 D with hD | hD
    · rw [TP, sum_eq_single 1 (fun i _ hi => by rw [row_zz, if_neg hi, c0, zero_mul])
        (fun hh => absurd (mem_range.mpr hD) hh), row_zz, if_pos rfl, comp_one hW, one_mul, pow_one, sub_self]
      intro p _; simp
    · refine (hZ.mono hD).sub (Ord.sum _ _ fun i hi => ?_)
      have := mem_range.mp hi
      rw [row_zz, if_neg (by omega), c0, zero_mul]; intro p _; simp
  have Tw : gT Z W ww = W := by
    refine (gT_uniq hZ _ fun D => ?_).symm
    rcases D with _ | D
    · exact Ord.zero _
    · rw [TP, sum_eq_single 0 (fun i _ hi => by rw [row_ww, if_neg hi, c0, zero_mul]) (by simp),
        row_ww, if_pos rfl, comp_X hW, pow_zero, mul_one, sub_self]
      intro p _; simp
  have dec : gT Z W φ - φ = (gT Z W (φ - (zz + ww)) - (φ - (zz + ww))) + (M (k + 1, k) β + M (k, k + 1) β') := by
    rw [hT.sub, hT.add, TX, Tw, hZd, hWd]; ring
  have od : Ord (2 * k + 1) (gT Z W φ - φ) := by rw [dec]; exact (big.mono (by omega)).add (o1.add o2)
  have at1 : ∀ p : ℕ × ℕ, p.1 + p.2 < 2 * k + 1 → cf (gT Z W φ) p = cf φ p := fun p hp => by
    have := od p hp; rwa [cf_sub, sub_eq_zero] at this
  refine ⟨gT Z W φ, ⟨hT.ord 1 φ h.o, by rw [at1 _ (by simp only; omega), h.a], by rw [at1 _ (by simp only; omega), h.b]⟩, ?_, od, ?_⟩
  · rw [← EE_hom hT h.o (fun F => (gT_rot hZ hW μ0 (rZ μ μ0) (rW μ μ0) F).symm)
      (fun F => (gT_rot hZ hW mi (rZ _ mi) (rW _ mi) F).symm), hE]
    have := hT.add 0 0; simpa using this
  · intro p hp
    rw [dec, cf_add, big p (by omega), zero_add, cf_add, cM, cM]
    rcases p with ⟨a, b⟩
    simp only [Prod.mk.injEq] at hp ⊢
    by_cases h1 : a = b + 1
    · rw [if_pos (by omega), if_neg (by omega), if_pos h1, add_zero]
    · by_cases h2 : b = a + 1
      · rw [if_neg (by omega), if_pos (by omega), if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2, add_zero]

/-- A formal solution. q is in the normalised variable x/(2cos(θ/2)); no symmetry of φ is assumed. -/
structure Sol (κ μ : ℂ) (q : PowerSeries ℂ) (φ : DS) : Prop where
  even : EvenQ q
  q0 : coeff 0 q = 1
  nrm : Nrm φ
  eq : EE κ μ q φ = 0

/-- **Uniqueness of q.** -/
theorem q_unique {κ μ : ℂ} {γ τ : ℝ} (μ0 : μ ≠ 0) (hκ : κ * (μ + μ⁻¹) = 1) (hγ : 0 < γ) (hd : Dio (μ * μ) γ τ)
    {q q' : PowerSeries ℂ} {φ φ' : DS} (s : Sol κ μ q φ) (s' : Sol κ μ q' φ') : q' = q := by
  have l0 : μ * μ ≠ 0 := mul_ne_zero μ0 μ0
  have κ0 : κ ≠ 0 := by rintro rfl; simp at hκ
  have c0 : μ + μ⁻¹ ≠ 0 := by intro h; rw [h, mul_zero] at hκ; exact zero_ne_one hκ
  have m1 : mlt κ (μ * μ) q 1 = 0 := by
    have := E_deg1 (κ := κ) μ0 hκ (s.even 1 (by decide)) s.nrm (p := (1, 0)) rfl
    rw [s.eq, s.nrm.a] at this; simpa using this.symm
  have main : ∀ n, 1 ≤ n → ∃ ψ, Sol κ μ q' ψ ∧ Ord n (ψ - φ) ∧ ∀ i < n + 1, coeff i (q' - q) = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨φ', s', s'.nrm.o.sub s.nrm.o, fun i hi => ?_⟩
      rw [map_sub]
      rcases i with _ | _ | i
      · rw [s.q0, s'.q0, sub_self]
      · rw [s.even 1 (by decide), s'.even 1 (by decide), sub_self]
      · omega
    | succ n hn ih =>
      obtain ⟨ψ, sψ, oψ, dψ⟩ := ih
      set u := ψ - φ with hu
      have eψ : φ + u = ψ := by rw [hu]; ring
      have eq' : q + (q' - q) = q' := by ring
      have lead := fun (p : ℕ × ℕ) (hp : p.1 + p.2 = n) =>
        lead_all (κ := κ) (q := q) (u := u) (dq := q' - q) μ0 hκ hn s.nrm.o (by rw [eψ]; exact sψ.nrm) oψ dψ hp
      rw [eψ, eq'] at lead
      simp only [sψ.eq, s.eq, cf_zero, zero_add] at lead
      -- the coefficient of q
      have dn : coeff (n + 1) (q' - q) = 0 := by
        rcases Nat.even_or_odd n with he | ho
        · rw [map_sub, s.even _ he.add_one, s'.even _ he.add_one, sub_self]
        · obtain ⟨k, hk⟩ := ho
          have := lead (k + 1, k) (by simp only; omega)
          simp only at this
          rw [show (((k + 1 : ℕ) : ℤ) - (k : ℤ)) = 1 by push_cast; ring, m1, zero_mul, zero_add, zpow_one, zpow_one] at this
          have b0 : ((n.choose (k + 1) : ℕ) : ℂ) / 2 ^ n ≠ 0 :=
            div_ne_zero (by exact_mod_cast (Nat.choose_pos (by omega)).ne') (by positivity)
          have n0 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
          have := (mul_eq_zero.mp this.symm).resolve_right b0
          have := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (div_ne_zero κ0 two_ne_zero) c0)
          exact (mul_eq_zero.mp this).resolve_right n0
      have dq' : ∀ i < n + 1 + 1, coeff i (q' - q) = 0 := fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact dψ i h
        · rw [h]; exact dn
      have un : ∀ p : ℕ × ℕ, p.1 + p.2 = n → p.1 ≠ p.2 + 1 → p.2 ≠ p.1 + 1 → cf u p = 0 := fun p hp h1 h2 => by
        have := lead p hp
        rw [dn] at this
        have h3 : mlt κ (μ * μ) q ((p.1 : ℤ) - p.2) * cf u p = 0 := by linear_combination -this
        exact (mul_eq_zero.mp h3).resolve_left (mlt_ne hγ hd l0 s.q0 m1 (by omega) (by omega))
      rcases Nat.even_or_odd n with he | ho
      · refine ⟨ψ, sψ, fun p hp => ?_, dq'⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with h | h
        · exact oψ p h
        · obtain ⟨j, hj⟩ := he
          exact un p h (by omega) (by omega)
      · obtain ⟨k, hk⟩ := ho
        rcases Nat.eq_zero_or_pos k with rfl | kp
        · refine ⟨ψ, sψ, fun p hp => ?_, dq'⟩
          have := sψ.nrm.sub_lin p (by omega); have h2 := s.nrm.sub_lin p (by omega)
          rw [cf_sub, sub_eq_zero] at this h2
          rw [cf_sub, this, h2, sub_self]
        · obtain ⟨χ, nχ, eχ, oχ, cχ⟩ := gauge_step μ0 sψ.nrm sψ.eq k kp (-cf u (k + 1, k)) (-cf u (k, k + 1))
          refine ⟨χ, ⟨sψ.even, sψ.q0, nχ, eχ⟩, fun p hp => ?_, dq'⟩
          have e : χ - φ = (χ - ψ) + u := by rw [hu]; ring
          rw [e, cf_add]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hp with h | h
          · rw [oχ p (by omega), oψ p h, add_zero]
          · rw [cχ p (by omega)]
            split_ifs with h1 h2
            · rw [show p = (k + 1, k) from Prod.ext (by simp only; omega) (by simp only; omega)]; ring
            · rw [show p = (k, k + 1) from Prod.ext (by simp only; omega) (by simp only; omega)]; ring
            · rw [un p h h1 h2, add_zero]
  ext i
  obtain ⟨_, _, _, h⟩ := main (i + 1) (by omega)
  have := h i (by omega)
  rwa [map_sub, sub_eq_zero] at this

end Treschev
