import Treschev.Order
set_option linter.deprecated false

/-! ℓ¹ norm on double series: algebra property, inverses, small divisors, derivatives. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-- ‖F‖_r = Σ |F_jk| r^{j+k}. -/
noncomputable def nm (r : ℝ) (F : DS) : ℝ≥0∞ := ∑' p : ℕ × ℕ, ‖cf F p‖ₑ * ENNReal.ofReal r ^ (p.1 + p.2)

theorem ext_cf {F G : DS} (h : ∀ p, cf F p = cf G p) : F = G := by
  ext n; have := h (n 0, n 1); rwa [cf, cf, ix_mk] at this

theorem cauchy (A B : ℕ → ℝ≥0∞) : ∑' N, ∑ p ∈ antidiagonal N, A p.1 * B p.2 = (∑' a, A a) * ∑' b, B b := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  have h1 := ENNReal.tsum_prod (f := fun a b => A a * B b)
  rw [← h1]
  have h2 := (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq (fun p : ℕ × ℕ => A p.1 * B p.2)
  rw [← h2]
  have h3 := ENNReal.tsum_sigma (β := fun N : ℕ => {x // x ∈ antidiagonal N}) (fun (_ : ℕ) p => A p.1.1 * B p.1.2)
  refine Eq.trans ?_ h3.symm
  refine tsum_congr fun N => ?_
  rw [tsum_fintype]
  exact (Finset.sum_coe_sort (antidiagonal N) (fun p => A p.1 * B p.2)).symm

variable (r : ℝ)

theorem nm_iter (F : DS) : nm r F = ∑' j, ∑' k, ‖cf F (j, k)‖ₑ * ENNReal.ofReal r ^ (j + k) :=
  ENNReal.tsum_prod (f := fun j k => ‖cf F (j, k)‖ₑ * ENNReal.ofReal r ^ (j + k))

theorem nm_mul (F G : DS) : nm r (F * G) ≤ nm r F * nm r G := by
  set R := ENNReal.ofReal r
  let A : ℕ → ℕ → ℝ≥0∞ := fun j k => ‖cf F (j, k)‖ₑ * R ^ (j + k)
  let B : ℕ → ℕ → ℝ≥0∞ := fun j k => ‖cf G (j, k)‖ₑ * R ^ (j + k)
  have pt : ∀ j k, ‖cf (F * G) (j, k)‖ₑ * R ^ (j + k) ≤
      ∑ a ∈ antidiagonal j, ∑ b ∈ antidiagonal k, A a.1 b.1 * B a.2 b.2 := fun j k => by
    rw [cf_mul]
    refine (mul_le_mul' ((enorm_sum_le _ _).trans (sum_le_sum fun a _ => enorm_sum_le _ _)) le_rfl).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun a ha => ?_
    rw [sum_mul]
    refine sum_le_sum fun b hb => le_of_eq ?_
    simp only [HasAntidiagonal.mem_antidiagonal] at ha hb
    simp only [A, B, enorm_mul]
    rw [← ha, ← hb, show a.1 + a.2 + (b.1 + b.2) = (a.1 + b.1) + (a.2 + b.2) by ring, pow_add]; ring
  rw [nm_iter, nm_iter r F, nm_iter r G]
  calc _ ≤ ∑' j, ∑' k, ∑ a ∈ antidiagonal j, ∑ b ∈ antidiagonal k, A a.1 b.1 * B a.2 b.2 :=
        ENNReal.tsum_le_tsum fun j => ENNReal.tsum_le_tsum fun k => pt j k
    _ = ∑' j, ∑ a ∈ antidiagonal j, (∑' k, A a.1 k) * ∑' k, B a.2 k := by
        refine tsum_congr fun j => ?_
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        exact sum_congr rfl fun a _ => cauchy (A a.1) (B a.2)
    _ = _ := cauchy (fun j => ∑' k, A j k) (fun j => ∑' k, B j k)

theorem nm_add (F G : DS) : nm r (F + G) ≤ nm r F + nm r G := by
  unfold nm; rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [cf_add, ← add_mul]; gcongr; exact enorm_add_le _ _
theorem nm_neg (F : DS) : nm r (-F) = nm r F := by
  unfold nm; congr 1; funext p; rw [show cf (-F) p = -cf F p by simp [cf], enorm_neg]
theorem nm_sub (F G : DS) : nm r (F - G) ≤ nm r F + nm r G := by
  rw [sub_eq_add_neg]; exact (nm_add r _ _).trans (by rw [nm_neg])

/-- constants -/
noncomputable def K (c : ℂ) : DS := MvPowerSeries.C c
theorem cf_K_mul (c : ℂ) (F : DS) (p) : cf (K c * F) p = c * cf F p := by
  rw [K, cf, MvPowerSeries.coeff_C_mul, cf]
theorem cf_K (c : ℂ) (p : ℕ × ℕ) : cf (K c) p = if p = (0, 0) then c else 0 := by
  have := cf_K_mul c 1 p; rw [mul_one, cf_one] at this; rw [this]; split_ifs <;> simp
theorem K_mul (a b : ℂ) : K a * K b = K (a * b) := by simp [K]
theorem K_one : K 1 = 1 := by simp [K]
theorem nm_K_mul (c : ℂ) (F : DS) : nm r (K c * F) = ‖c‖ₑ * nm r F := by
  unfold nm; rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [cf_K_mul, enorm_mul, mul_assoc]
theorem nm_K (c : ℂ) : nm r (K c) = ‖c‖ₑ := by
  unfold nm
  rw [tsum_eq_single (0, 0) (fun p h => by rw [cf_K, if_neg h]; simp)]
  simp [cf_K]
theorem coef_le (F : DS) (p : ℕ × ℕ) : ‖cf F p‖ₑ * ENNReal.ofReal r ^ (p.1 + p.2) ≤ nm r F :=
  ENNReal.le_tsum (f := fun p : ℕ × ℕ => ‖cf F p‖ₑ * ENNReal.ofReal r ^ (p.1 + p.2)) p

theorem nm_mono {s : ℝ} (h : s ≤ r) (F : DS) : nm s F ≤ nm r F :=
  ENNReal.tsum_le_tsum fun p => by gcongr

/-- truncation -/
noncomputable def tr (M : ℕ) (F : DS) : DS := ofCf fun p => if p.1 < M ∧ p.2 < M then cf F p else 0
theorem tr_le (M : ℕ) (F : DS) : nm r (tr M F) ≤ nm r F := ENNReal.tsum_le_tsum fun p => by
  rw [tr, cf_ofCf]; split_ifs <;> simp
theorem tr_fin (M : ℕ) (F : DS) : nm r (tr M F) ≠ ⊤ := by
  unfold nm
  rw [tsum_eq_sum (s := range M ×ˢ range M) (fun p hp => by
    rw [tr, cf_ofCf, if_neg (by simpa [mem_product] using hp)]; simp)]
  exact ENNReal.sum_ne_top.mpr fun p _ => ENNReal.mul_ne_top enorm_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
theorem tr_mul (M : ℕ) (F G : DS) : nm r (tr M (F * G)) ≤ nm r (tr M F) * nm r (tr M G) := by
  have : tr M (F * G) = tr M (tr M F * tr M G) := ext_cf fun p => by
    simp only [tr, cf_ofCf]
    by_cases h : p.1 < M ∧ p.2 < M
    · rw [if_pos h, if_pos h, cf_mul, cf_mul]
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at ha hb
      rw [cf_ofCf, cf_ofCf, if_pos (by constructor <;> simp only <;> omega), if_pos (by constructor <;> simp only <;> omega)]
    · rw [if_neg h, if_neg h]
  rw [this]; exact (tr_le r _ _).trans (nm_mul r _ _)
theorem nm_of_tr (F : DS) (c : ℝ≥0∞) (h : ∀ M, nm r (tr M F) ≤ c) : nm r F ≤ c := by
  unfold nm
  refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
  obtain ⟨M, hM⟩ : ∃ M, ∀ p ∈ s, p.1 < M ∧ p.2 < M :=
    ⟨s.sup (fun p => p.1 + p.2) + 1, fun p hp => by
      have := Finset.le_sup (f := fun p : ℕ × ℕ => p.1 + p.2) hp; constructor <;> omega⟩
  refine le_trans (le_of_eq (sum_congr rfl fun p hp => ?_)) ((ENNReal.sum_le_tsum s).trans (h M))
  rw [tr, cf_ofCf, if_pos (hM p hp)]

/-- Inverse of a series close to a nonzero constant. -/
theorem exists_inv (G : DS) (c : ℂ) (hc : c ≠ 0) (h : nm r (G - K c) ≤ ENNReal.ofReal (‖c‖ / 2)) :
    ∃ G' : DS, G * G' = 1 ∧ nm r G' ≤ ENNReal.ofReal (2 / ‖c‖) := by
  have pc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have g0 : cf G (0, 0) ≠ 0 := by
    intro h0
    have a := (coef_le r (G - K c) (0, 0)).trans h
    rw [cf_sub, h0, cf_K, if_pos rfl, zero_sub, enorm_neg, add_zero, pow_zero, mul_one, ← ofReal_norm,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at a
    linarith
  have u : IsUnit G := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, ← cf_const]; exact isUnit_iff_ne_zero.mpr g0
  obtain ⟨G', hG⟩ := u.exists_right_inv
  refine ⟨G', hG, nm_of_tr r _ _ fun M => ?_⟩
  have e : K c * G' = 1 - (G - K c) * G' := by rw [sub_mul, hG]; ring
  have t : ∀ F H : DS, tr M (F - H) = tr M F - tr M H := fun F H => ext_cf fun p => by
    simp only [tr, cf_ofCf, cf_sub]; split_ifs <;> simp
  have e2 : K c * tr M G' = tr M 1 - tr M ((G - K c) * G') := by
    rw [← t, ← e]; refine ext_cf fun p => ?_
    simp only [tr, cf_K_mul, cf_ofCf]; split_ifs <;> simp
  have b : ‖c‖ₑ * nm r (tr M G') ≤ 1 + ENNReal.ofReal (‖c‖ / 2) * nm r (tr M G') := by
    rw [← nm_K_mul, e2]
    refine (nm_sub r _ _).trans (add_le_add ?_ ((tr_mul r M _ _).trans (mul_le_mul' ((tr_le r _ _).trans h) le_rfl)))
    refine (tr_le r _ _).trans ?_
    rw [← K_one, nm_K]; simp
  obtain ⟨x, hx⟩ : ∃ x : NNReal, (x : ℝ≥0∞) = nm r (tr M G') := ⟨_, ENNReal.coe_toNNReal (tr_fin r M G')⟩
  rw [← hx] at b ⊢
  have x0 : (0 : ℝ) ≤ x := x.2
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul pc.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at b
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ pc]; linarith

/-! ### Fourier multipliers and small divisors -/

noncomputable def mult (d : ℕ × ℕ → ℂ) (F : DS) : DS := ofCf fun p => d p * cf F p

theorem mult_bound (d : ℕ × ℕ → ℂ) (F : DS) (δ M : ℝ) (hM : 0 ≤ M) (hr : 0 ≤ r)
    (h : ∀ p : ℕ × ℕ, ‖d p‖ * Real.exp (-δ) ^ (p.1 + p.2) ≤ M) :
    nm (r * Real.exp (-δ)) (mult d F) ≤ ENNReal.ofReal M * nm r F := by
  unfold nm; rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [mult, cf_ofCf, enorm_mul, ENNReal.ofReal_mul hr, mul_pow]
  calc _ = (‖d p‖ₑ * ENNReal.ofReal (Real.exp (-δ)) ^ (p.1 + p.2)) * (‖cf F p‖ₑ * ENNReal.ofReal r ^ (p.1 + p.2)) := by ring
    _ ≤ _ := by
      gcongr
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (h p)

/-- x^τ e^{-δx} ≤ (τ/δ)^τ. -/
theorem rpow_exp (x δ τ : ℝ) (hx : 0 ≤ x) (hδ : 0 < δ) (hτ : 0 < τ) :
    x ^ τ * Real.exp (-(δ * x)) ≤ (τ / δ) ^ τ := by
  have h : δ * x / τ ≤ Real.exp (δ * x / τ) := by linarith [Real.add_one_le_exp (δ * x / τ)]
  have h2 : (δ * x / τ) ^ τ ≤ Real.exp (δ * x) := by
    calc _ ≤ Real.exp (δ * x / τ) ^ τ := Real.rpow_le_rpow (by positivity) h hτ.le
      _ = _ := by rw [← Real.exp_mul]; congr 1; field_simp
  have h3 : x ^ τ = (τ / δ) ^ τ * (δ * x / τ) ^ τ := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
  rw [h3, mul_assoc]
  refine mul_le_of_le_one_right (by positivity) ?_
  calc _ ≤ Real.exp (δ * x) * Real.exp (-(δ * x)) := by gcongr
    _ = 1 := by rw [← Real.exp_add]; simp

/-- The loss caused by the small divisors. -/
noncomputable def Mdiv (γ τ δ : ℝ) : ℝ := 3 / γ * (τ / δ) ^ τ

/-- Diophantine condition. -/
def Dio (lam : ℂ) (γ τ : ℝ) : Prop := ∀ s : ℤ, s ≠ 0 → γ * |(s : ℝ)| ^ (-τ) ≤ ‖lam ^ s - 1‖

theorem divisor (lam : ℂ) (γ τ δ : ℝ) (hγ : 0 < γ) (hτ : 0 < τ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hd : Dio lam γ τ)
    (s : ℤ) (N : ℕ) (hs : s ≠ 0) (hN : |s| ≤ N + 1) (x : ℂ) (hx : ‖x‖ = ‖lam ^ s - 1‖) :
    ‖x⁻¹‖ * Real.exp (-δ) ^ N ≤ Mdiv γ τ δ := by
  have s0 : (0 : ℝ) < |(s : ℝ)| := abs_pos.mpr (by exact_mod_cast hs)
  have a := hd s hs
  have p : 0 < γ * |(s : ℝ)| ^ (-τ) := by positivity
  have sN : |(s : ℝ)| ≤ (N : ℝ) + 1 := by exact_mod_cast hN
  have b : ‖x⁻¹‖ ≤ 1 / γ * ((N : ℝ) + 1) ^ τ := by
    rw [norm_inv, hx]
    calc _ ≤ (γ * |(s : ℝ)| ^ (-τ))⁻¹ := inv_anti₀ p a
      _ = 1 / γ * |(s : ℝ)| ^ τ := by rw [mul_inv, Real.rpow_neg s0.le, inv_inv, one_div]
      _ ≤ _ := by gcongr
  have e : Real.exp (-δ) ^ N = Real.exp δ * Real.exp (-(δ * ((N : ℝ) + 1))) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  have e3 : Real.exp δ ≤ 3 := (Real.exp_le_exp.mpr hδ1).trans (by linarith [Real.exp_one_lt_d9])
  have c := rpow_exp ((N : ℝ) + 1) δ τ (by positivity) hδ hτ
  rw [e]
  calc _ ≤ (1 / γ * ((N : ℝ) + 1) ^ τ) * (3 * Real.exp (-(δ * ((N : ℝ) + 1)))) := by gcongr
    _ = 3 / γ * (((N : ℝ) + 1) ^ τ * Real.exp (-(δ * ((N : ℝ) + 1)))) := by ring
    _ ≤ _ := by unfold Mdiv; gcongr

/-! ### Derivatives -/
noncomputable def dz (F : DS) : DS := ofCf fun p => ((p.1 : ℂ) + 1) * cf F (p.1 + 1, p.2)

theorem dz_bound (F : DS) (δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    nm (r * Real.exp (-δ)) (dz F) ≤ ENNReal.ofReal (3 / (r * δ)) * nm r F := by
  rw [nm_iter, nm_iter, ← ENNReal.tsum_mul_left]
  have key : ∀ j k, ‖cf (dz F) (j, k)‖ₑ * ENNReal.ofReal (r * Real.exp (-δ)) ^ (j + k) ≤
      ENNReal.ofReal (3 / (r * δ)) * (‖cf F (j + 1, k)‖ₑ * ENNReal.ofReal r ^ (j + 1 + k)) := fun j k => by
    have h1 : ((j : ℝ) + 1) * Real.exp (-δ) ^ (j + k) ≤ 3 / δ := by
      have a : δ * ((j : ℝ) + 1) ≤ Real.exp (δ * (j + 1)) := by linarith [Real.add_one_le_exp (δ * ((j : ℝ) + 1))]
      have b : Real.exp (-δ) ^ (j + k) ≤ Real.exp (-δ) ^ j :=
        pow_le_pow_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) (by omega)
      have e : Real.exp (-δ) ^ j = Real.exp δ * Real.exp (-(δ * ((j : ℝ) + 1))) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
      have e3 : Real.exp δ ≤ 3 := (Real.exp_le_exp.mpr hδ1).trans (by linarith [Real.exp_one_lt_d9])
      have one : Real.exp (δ * ((j : ℝ) + 1)) * Real.exp (-(δ * ((j : ℝ) + 1))) = 1 := by
        rw [← Real.exp_add]; simp
      rw [le_div_iff₀ hδ]
      calc _ ≤ ((j : ℝ) + 1) * (Real.exp δ * Real.exp (-(δ * ((j : ℝ) + 1)))) * δ := by rw [← e]; gcongr
        _ = Real.exp δ * ((δ * ((j : ℝ) + 1)) * Real.exp (-(δ * ((j : ℝ) + 1)))) := by ring
        _ ≤ 3 * (Real.exp (δ * ((j : ℝ) + 1)) * Real.exp (-(δ * ((j : ℝ) + 1)))) := by gcongr
        _ = 3 := by rw [one, mul_one]
    have cn : ‖((j : ℂ) + 1)‖ₑ = ENNReal.ofReal ((j : ℝ) + 1) := by
      rw [← ofReal_norm]; congr 1
      have : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have main : ENNReal.ofReal ((j : ℝ) + 1) * ENNReal.ofReal (r * Real.exp (-δ)) ^ (j + k) ≤
        ENNReal.ofReal (3 / (r * δ)) * ENNReal.ofReal r ^ (j + 1 + k) := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc _ = (((j : ℝ) + 1) * Real.exp (-δ) ^ (j + k)) * r ^ (j + k) := by rw [mul_pow]; ring
        _ ≤ 3 / δ * r ^ (j + k) := by gcongr
        _ = _ := by rw [show j + 1 + k = (j + k) + 1 by ring, pow_succ]; field_simp
    rw [dz, cf_ofCf, enorm_mul, cn]
    calc _ = ‖cf F (j + 1, k)‖ₑ * (ENNReal.ofReal ((j : ℝ) + 1) * ENNReal.ofReal (r * Real.exp (-δ)) ^ (j + k)) := by ring
      _ ≤ ‖cf F (j + 1, k)‖ₑ * (ENNReal.ofReal (3 / (r * δ)) * ENNReal.ofReal r ^ (j + 1 + k)) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑' j, ∑' k, ENNReal.ofReal (3 / (r * δ)) * (‖cf F (j + 1, k)‖ₑ * ENNReal.ofReal r ^ (j + 1 + k)) :=
        ENNReal.tsum_le_tsum fun j => ENNReal.tsum_le_tsum fun k => key j k
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1)
        (fun j => ENNReal.ofReal (3 / (r * δ)) * ∑' k, ‖cf F (j, k)‖ₑ * ENNReal.ofReal r ^ (j + k)) |>.trans' (le_of_eq
          (tsum_congr fun j => ENNReal.tsum_mul_left))

end Treschev
