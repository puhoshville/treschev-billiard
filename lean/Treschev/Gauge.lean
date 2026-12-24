import Treschev.Leading
set_option linter.deprecated false

/-! The change of variables z → Z, w → W on double series. -/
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

/-- A formal solution. q is in the normalised variable x/(2cos(θ/2)); no symmetry of φ is assumed. -/
structure Sol (κ μ : ℂ) (q : PowerSeries ℂ) (φ : DS) : Prop where
  even : EvenQ q
  q0 : coeff 0 q = 1
  nrm : Nrm φ
  eq : EE κ μ q φ = 0

end Treschev
