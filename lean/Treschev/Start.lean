import Treschev.Germ
import Treschev.Close
set_option linter.deprecated false

/-! The first approximation (q°, χ°). -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

variable {θ : ℝ}
theorem cf_chi0 (p : ℕ × ℕ) : cf chi0 p = if p.1 + p.2 = 1 then 1 else 0 := by
  have h := cf_lin_pow 1 p
  rw [pow_one] at h; rw [chi0, h]
  split_ifs with e
  · have : p.1 = 0 ∨ p.1 = 1 := by omega
    rcases this with a | a <;> rw [a] <;> simp
  · rfl
theorem nrm_chi0 : Nrm chi0 :=
  ⟨fun p hp => by rw [cf_chi0, if_neg (by omega)], by rw [cf_chi0]; simp, by rw [cf_chi0]; simp⟩
theorem odd_chi0 : OddS chi0 := fun p hp => by
  rw [cf_chi0, if_neg fun h => by rw [h] at hp; exact absurd hp (by decide)]
theorem even_q0 : EvenQ (q0 θ) := fun i hi => by
  rw [coeff_q0, if_neg (by rintro rfl; exact absurd hi (by decide)), if_neg (by rintro rfl; exact absurd hi (by decide))]

theorem start_St (hθ : Real.cos (θ / 2) ≠ 0) {r : ℝ} (hr : 0 < r) : St θ (q0 θ) chi0 r r := by
  have w0 : wn r 0 = 0 := by simp [wn]
  refine ⟨hr, le_rfl, even_q0, fun i _ => by rw [sub_self, map_zero], odd_chi0, fun p => ?_, fun p _ => by rw [sub_self, cf_zero], ?_,
    by rw [sub_self, map_zero, w0]; exact zero_le, by rw [sub_self, w0]; exact zero_le⟩
  · rw [cf_chi0, cf_chi0, Prod.fst_swap, Prod.snd_swap, add_comm]
  · rw [mm_chi0 hθ]
    ext N
    rw [coeff_diag, PowerSeries.coeff_X]
    have e : ∀ p ∈ antidiagonal N, cf (K (1 / 2) * (zz + ww)) p = 1 / 2 * if N = 1 then 1 else 0 := fun p hp => by
      rw [cf_K_mul, ← chi0, cf_chi0, HasAntidiagonal.mem_antidiagonal.mp hp]
    rw [sum_congr rfl e]
    split_ifs with h
    · subst h; simp
    · simp

/-- The multiplier vanishes at s = 1. -/
theorem mlt_q0 (hθ : Real.cos (θ / 2) ≠ 0) : mlt (ka θ) (mu θ * mu θ) (q0 θ) 1 = 0 := by
  have c0 : ((Real.cos (θ / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hθ
  have a := mu_add (θ := θ)
  have hi : mu θ * (mu θ)⁻¹ = 1 := mul_inv_cancel₀ mu_ne
  have t : ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 + ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq (θ / 2)
  have b : mu θ * mu θ + (mu θ)⁻¹ * (mu θ)⁻¹ = 4 * ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 - 2 := by
    linear_combination (mu θ + (mu θ)⁻¹ + 2 * ((Real.cos (θ / 2) : ℝ) : ℂ)) * a - 2 * hi
  rw [mlt, Aq, coeff_q0, coeff_q0, zpow_one, zpow_one, mul_inv, b, ka]
  simp only [if_true, OfNat.ofNat_ne_zero, if_false]
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  field_simp
  linear_combination 16 * ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 * t

/-- E(q°,χ°) = O₃ -/
theorem start_ord (hθ : Real.cos (θ / 2) ≠ 0) : Ord 3 (EE (ka θ) (mu θ) (q0 θ) chi0) := fun p hp => by
  by_cases h : p.1 + p.2 = 1
  · rw [E_deg1 mu_ne (ka_mu hθ) (even_q0 1 (by decide)) nrm_chi0 h]
    have : (p.1 : ℤ) - p.2 = 1 ∨ (p.1 : ℤ) - p.2 = -1 := by omega
    rcases this with e | e
    · rw [e, mlt_q0 hθ, zero_mul]
    · rw [e, mlt_neg, mlt_q0 hθ, zero_mul]
  · refine even_of_par (par_all nrm_chi0.o (par_of_odd odd_chi0) even_q0).1 p ?_
    have : p.1 + p.2 = 0 ∨ p.1 + p.2 = 2 := by omega
    rcases this with e | e <;> rw [e] <;> decide

theorem n1_exp {c : PowerSeries ℂ} (h : ∀ i, ‖coeff i c‖ ≤ 1 / i.factorial) {y : ℝ} (hy : 0 ≤ y) : n1 y c ≠ ⊤ := by
  refine ne_top_of_le_ne_top (Real.summable_pow_div_factorial y).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun i => ?_)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow hy, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ 1 / (i.factorial : ℝ) * y ^ i := by gcongr; exact h i
    _ = _ := by ring
theorem n1_poly {c : PowerSeries ℂ} {n : ℕ} (h : ∀ i, n ≤ i → coeff i c = 0) (y : ℝ) : n1 y c ≠ ⊤ := by
  rw [n1, tsum_eq_sum (s := range n) fun i hi => by rw [h i (by simpa using hi), enorm_zero, zero_mul]]
  exact ENNReal.sum_ne_top.mpr fun i _ => by finiteness
theorem comp_fin {r : ℝ} {c : PowerSeries ℂ} {G : DS} (o : Ord 1 G) (hc : ∀ y : ℝ, 0 ≤ y → n1 y c ≠ ⊤) (h : nm r G ≠ ⊤) :
    nm r (comp c G) ≠ ⊤ :=
  ne_top_of_le_ne_top (hc _ ENNReal.toReal_nonneg) (comp_le c o (ENNReal.ofReal_toReal h).ge)

/-- E(q°,χ°) converges for all z, w. -/
theorem start_fin (r : ℝ) : nm r (EE (ka θ) (mu θ) (q0 θ) chi0) ≠ ⊤ := by
  have add : ∀ {F G : DS}, nm r F ≠ ⊤ → nm r G ≠ ⊤ → nm r (F + G) ≠ ⊤ := fun a b =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨a, b⟩) (nm_add r _ _)
  have sub : ∀ {F G : DS}, nm r F ≠ ⊤ → nm r G ≠ ⊤ → nm r (F - G) ≠ ⊤ := fun a b =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨a, b⟩) (nm_sub r _ _)
  have mul : ∀ {F G : DS}, nm r F ≠ ⊤ → nm r G ≠ ⊤ → nm r (F * G) ≠ ⊤ := fun a b =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top a b) (nm_mul r _ _)
  have rt : ∀ {F : DS} {ν : ℂ}, ‖ν‖ = 1 → nm r F ≠ ⊤ → nm r (rot ν F) ≠ ⊤ := fun h a => ne_top_of_le_ne_top a (nm_rot r h _)
  have k : ∀ c : ℂ, nm r (K c) ≠ ⊤ := fun c => by rw [nm_K]; exact enorm_ne_top
  have μi : ‖(mu θ)⁻¹‖ = 1 := by rw [norm_inv, mu_norm, inv_one]
  have hz : nm r zz ≠ ⊤ := by rw [nm_X]; exact ENNReal.ofReal_ne_top
  have hw : nm r ww ≠ ⊤ := by
    have : ww = sw zz := ext_cf fun p => by
      have a := cf_wpow 1 p; have b := cf_Xpow 1 p.swap
      rw [pow_one] at a b; rw [cf_sw, a, b]
      rcases p with ⟨x, y⟩; simp [and_comm]
    rw [this, nm_sw]; exact hz
  have hc : nm r chi0 ≠ ⊤ := add hz hw
  have o := nrm_chi0.o
  have fm : nm r (mm (ka θ) (mu θ) chi0) ≠ ⊤ := mul (k _) (add (rt μi hc) (rt mu_norm hc))
  have fd : nm r (dm (mu θ) chi0) ≠ ⊤ := mul (k _) (sub (rt μi hc) (rt mu_norm hc))
  have fC : nm r (CC (mu θ) chi0) ≠ ⊤ := comp_fin (dm_ord o) (fun _ => n1_exp cos_coef) fd
  have fS : nm r (SS (mu θ) chi0) ≠ ⊤ := comp_fin (dm_ord o) (fun _ => n1_exp sin_coef) fd
  have z3 : ∀ i, 3 ≤ i → coeff i (q0 θ) = 0 := fun i hi => by rw [coeff_q0, if_neg (by omega), if_neg (by omega)]
  have fQ : nm r (QQ (ka θ) (mu θ) chi0 (q0 θ)) ≠ ⊤ := comp_fin (mm_ord o) (fun y _ => n1_poly z3 y) fm
  have fQ1 : nm r (QQ (ka θ) (mu θ) chi0 (dd (q0 θ))) ≠ ⊤ :=
    comp_fin (mm_ord o) (fun y _ => n1_poly (n := 3) (fun i hi => by rw [coeff_dd, z3 _ (by omega), zero_mul]) y) fm
  have a := mul (mul (k (ka θ / 2)) fQ1) fC
  have b := mul (mul (k (1 / 2)) fQ) fS
  exact add (rt mu_norm (sub a b)) (rt μi (add a b))

theorem start_E (hθ : Real.cos (θ / 2) ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r, 0 < r → r ≤ 1 → nm r (EE (ka θ) (mu θ) (q0 θ) chi0) ≤ ENNReal.ofReal (L * r ^ 3) :=
  ⟨_, ENNReal.toReal_nonneg, fun r h0 h1 => (nm_low (start_ord hθ) h0.le h1 one_pos).trans (by
    conv_lhs => rw [← ENNReal.ofReal_toReal (start_fin 1)]
    rw [← ENNReal.ofReal_mul (by positivity), div_one, mul_comm])⟩

end Treschev
