import Treschev.Start
import Treschev.Limit
set_option linter.deprecated false

/-! # The theorem, in the original variables. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-- The Euler-Lagrange equation ∂₂S(φ⁻,φ) + ∂₁S(φ,φ⁺) with S(a,b) = f((a+b)/2) cos((a-b)/2),
φ^±(z,w) = φ(λ^{±1}z, λ^{∓1}w), where 1/2 f'(m) cos d ± 1/2 f(m) sin d are the partial derivatives of S. -/
noncomputable def EL (lam : ℂ) (f : PowerSeries ℂ) (φ : DS) : DS :=
  (K (1 / 2) * comp (dd f) (K (1 / 2) * (rot lam⁻¹ φ + φ)) * comp cosc (K (1 / 2) * (rot lam⁻¹ φ - φ)) +
    K (1 / 2) * comp f (K (1 / 2) * (rot lam⁻¹ φ + φ)) * comp sinc (K (1 / 2) * (rot lam⁻¹ φ - φ))) +
  (K (1 / 2) * comp (dd f) (K (1 / 2) * (φ + rot lam φ)) * comp cosc (K (1 / 2) * (φ - rot lam φ)) -
    K (1 / 2) * comp f (K (1 / 2) * (φ + rot lam φ)) * comp sinc (K (1 / 2) * (φ - rot lam φ)))

/-- A formal solution: f even, f(0) = 1, φ = z + w + O₂. No symmetry or convergence is assumed. -/
structure Formal (lam : ℂ) (f : PowerSeries ℂ) (φ : DS) : Prop where
  even : ∀ i, Odd i → coeff i f = 0
  f0 : coeff 0 f = 1
  z0 : cf φ (0, 0) = 0
  z1 : cf φ (1, 0) = 1
  z2 : cf φ (0, 1) = 1
  eq : EL lam f φ = 0

theorem comp_scale {κ t : ℂ} (κ0 : κ ≠ 0) {c c' : PowerSeries ℂ} (h : ∀ i, coeff i c' = t * κ⁻¹ ^ i * coeff i c) {G : DS} (o : Ord 1 G) :
    comp c' (K κ * G) = K t * comp c G := ext_cf fun p => by
  have Kp : ∀ n, K κ ^ n = K (κ ^ n) := fun n => by rw [K, K, map_pow]
  rw [cf_K_mul, cf_comp o, cf_comp (o.K _), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [h, mul_pow, Kp, cf_K_mul, inv_pow]; field_simp

theorem EL_eq {κ μ : ℂ} (κ0 : κ ≠ 0) (μ0 : μ ≠ 0) (f : PowerSeries ℂ) {φ : DS} (o : Ord 1 φ) :
    EE κ μ (PowerSeries.rescale κ⁻¹ f) φ = EL (μ * μ) f φ := by
  have mi := inv_ne_zero μ0
  have c0 : ∀ i, coeff i (PowerSeries.rescale κ⁻¹ f) = 1 * κ⁻¹ ^ i * coeff i f := fun i => by rw [PowerSeries.coeff_rescale, one_mul]
  have c1 : ∀ i, coeff i (dd (PowerSeries.rescale κ⁻¹ f)) = κ⁻¹ * κ⁻¹ ^ i * coeff i (dd f) := fun i => by
    rw [coeff_dd, coeff_dd, PowerSeries.coeff_rescale, pow_succ]; ring
  have kκ : K (κ / 2) = K κ * K (1 / 2) := by rw [K_mul]; congr 1; ring
  have kk1 : ∀ F : DS, K (κ / 2) * (K κ⁻¹ * F) = K (1 / 2) * F := fun F => by
    rw [← mul_assoc, K_mul]; congr 2; field_simp
  have go : ∀ ν : ℂ, ν ≠ 0 → ∀ A B : DS, rot ν (rot μ⁻¹ φ) = A → rot ν (rot μ φ) = B →
      rot ν (mm κ μ φ) = K κ * (K (1 / 2) * (A + B)) ∧ rot ν (dm μ φ) = K (1 / 2) * (A - B) := fun ν hν A B a b => by
    have H := hom_rot hν
    refine ⟨?_, ?_⟩
    · rw [mm, kk, H.K, H.add, a, b, kκ]; ring
    · rw [dm, ll, H.K, H.sub, a, b]
  have e2 : (μ * μ)⁻¹ = μ⁻¹ * μ⁻¹ := mul_inv _ _
  obtain ⟨m1, d1⟩ := go μ μ0 φ (rot (μ * μ) φ) (by rw [rot_rot, mul_inv_cancel₀ μ0, rot_one']) (rot_rot _ _ _)
  obtain ⟨m2, d2⟩ := go μ⁻¹ mi (rot (μ * μ)⁻¹ φ) φ (by rw [rot_rot, e2]) (by rw [rot_rot, inv_mul_cancel₀ μ0, rot_one'])
  have om := mm_ord (κ := κ) (μ := μ) o
  have od := dm_ord (μ := μ) o
  have oA : Ord 1 (K (1 / 2) * (φ + rot (μ * μ) φ)) := (o.add (o.mult _)).K _
  have oB : Ord 1 (K (1 / 2) * (rot (μ * μ)⁻¹ φ + φ)) := ((o.mult _).add o).K _
  have H1 := hom_rot μ0
  have H2 := hom_rot mi
  have k1 : ∀ ν : ℂ, rot ν (kk κ) = K (κ / 2) := fun ν => rot_K _
  have l1 : ∀ ν : ℂ, rot ν ll = K (1 / 2) := fun ν => rot_K _
  rw [EE, Ya, Yb, H1.sub, H2.add]
  simp only [H1.mul, H2.mul, k1, l1, QQ, CC, SS, hom_comp H1 om, hom_comp H2 om, hom_comp H1 od, hom_comp H2 od, m1, m2, d1, d2,
    comp_scale κ0 c0 oA, comp_scale κ0 c1 oA, comp_scale κ0 c0 oB, comp_scale κ0 c1 oB, kk1, K_one, one_mul]
  rw [EL]; ring

theorem Dio.max {lam : ℂ} {γ τ : ℝ} (hγ : 0 < γ) (h : Dio lam γ τ) : Dio lam γ (max τ 1) := fun s hs => by
  refine le_trans ?_ (h s hs)
  have : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs
  have := Real.rpow_le_rpow_of_exponent_le this (neg_le_neg (le_max_left τ 1))
  gcongr

/-- Existence of a convergent solution. -/
theorem exists_convergent {θ γ τ : ℝ} (hθ : Real.cos (θ / 2) ≠ 0) (hγ : 0 < γ) (hτ : 0 < τ) (hd : Dio (mu θ * mu θ) γ τ)
    (hκ : ka θ * (mu θ + (mu θ)⁻¹) = 1) :
    ∃ (q : PowerSeries ℂ) (φ : DS), Sol (ka θ) (mu θ) q φ ∧ Sym φ ∧ OddS φ ∧ Cv (emb q) ∧ Cv φ := by
  obtain ⟨q, φ, h0, w0, r, L, q0, h00, w00, hr, hL, S⟩ := start_St hθ hγ hd hκ
  obtain ⟨C, C1, A⟩ := all_steps θ γ τ 1 h0 w0 5 hθ hγ hτ zero_le_one h00 w00 (by norm_num) hd
  set B := L + 2 * C * L + 1 with hB
  have CL : 0 ≤ C * L := by positivity
  have B1 : 1 ≤ B := by rw [hB]; linarith
  set m := min (1 / 400) (min (‖h0‖ / 4) (‖w0‖ / 4)) with hm
  have m0 : 0 < m := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  set s := min r (min 1 (m / B))
  have s0 : 0 < s := lt_min hr (lt_min one_pos (by positivity))
  have s1 : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have sB : B * s ≤ m := by
    have : s ≤ m / B := (min_le_right _ _).trans (min_le_right _ _)
    calc B * s ≤ B * (m / B) := by gcongr
      _ = m := by field_simp
  obtain ⟨st, e⟩ := S s s0 (min_le_left _ _)
  have Ye : C * s⁻¹ ^ 3 * (L * s ^ 5) = C * L * s ^ 2 := by field_simp
  have s2 : C * L * s ^ 2 ≤ C * L * s := by gcongr; nlinarith
  have tot : L * s + 2 * (C * s⁻¹ ^ 3 * (L * s ^ 5)) ≤ m := by
    rw [Ye]; have : B * s = L * s + 2 * (C * L * s) + s := by rw [hB]; ring
    linarith
  have a1 : m ≤ 1 / 400 := min_le_left _ _
  have a2 : m ≤ ‖h0‖ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have a3 : m ≤ ‖w0‖ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have Y0 : 0 ≤ C * s⁻¹ ^ 3 * (L * s ^ 5) := by rw [Ye]; positivity
  have t0 : 0 ≤ L * s := by positivity
  obtain ⟨Q, Φ, R, Q0, -, H⟩ := A q φ s (L * s) (L * s ^ 5) st s1 (by positivity) e (by linarith) (by linarith) (by linarith) (by linarith)
  exact limit_solution hθ zero_le_one s0 (by linarith) Y0 (by linarith) (by rw [Q0]; exact q0) H

theorem summable_of_n1 {f : PowerSeries ℂ} (h : Cv (emb f)) : ∃ r : ℝ, 0 < r ∧ Summable fun i => ‖coeff i f‖ * r ^ i := by
  obtain ⟨r, hr, a⟩ := h
  rw [← n1_emb] at a
  refine ⟨r, hr, (ENNReal.summable_toReal a).congr fun i => ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, toReal_enorm]
theorem summable_of_nm {F : DS} (h : Cv F) : ∃ r : ℝ, 0 < r ∧ Summable fun p : ℕ × ℕ => ‖cf F p‖ * r ^ (p.1 + p.2) := by
  obtain ⟨r, hr, a⟩ := h
  refine ⟨r, hr, (ENNReal.summable_toReal a).congr fun p => ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, toReal_enorm]

/-- The theorem without the reality of f. -/
theorem treschev_complex (θ γ τ : ℝ) (hγ : 0 < γ)
    (hd : ∀ s : ℤ, s ≠ 0 → γ * |(s : ℝ)| ^ (-τ) ≤ ‖Complex.exp (θ * Complex.I) ^ s - 1‖) :
    ∃ f : PowerSeries ℂ,
      (∃ r : ℝ, 0 < r ∧ Summable fun i => ‖coeff i f‖ * r ^ i) ∧
      (∃ φ : DS, Formal (Complex.exp (θ * Complex.I)) f φ ∧ (∀ p, cf φ p.swap = cf φ p) ∧ (∀ p, Even (p.1 + p.2) → cf φ p = 0) ∧
        ∃ r : ℝ, 0 < r ∧ Summable fun p : ℕ × ℕ => ‖cf φ p‖ * r ^ (p.1 + p.2)) ∧
      ∀ (f' : PowerSeries ℂ) (φ' : DS), Formal (Complex.exp (θ * Complex.I)) f' φ' → f' = f := by
  have hl : Complex.exp (θ * Complex.I) = mu θ * mu θ := by rw [mu, ← Complex.exp_add]; congr 1; push_cast; ring
  have hd' : Dio (mu θ * mu θ) γ (max τ 1) := by rw [← hl]; exact Dio.max hγ hd
  have hτ : 0 < max τ 1 := lt_max_of_lt_right one_pos
  rw [hl]
  have μ0 : mu θ ≠ 0 := Complex.exp_ne_zero _
  have two : mu θ + (mu θ)⁻¹ = 2 * (Real.cos (θ / 2) : ℝ) := by
    rw [mu, ← Complex.exp_neg, Complex.ofReal_cos, Complex.two_cos, neg_mul]
  have hθ : Real.cos (θ / 2) ≠ 0 := fun h => by
    rw [h, Complex.ofReal_zero, mul_zero] at two
    refine dio_ne hγ hd' 2 (by norm_num) ?_
    have hi := mul_inv_cancel₀ μ0
    have : mu θ * mu θ = -1 := by linear_combination mu θ * two - hi
    rw [this]; norm_num
  have c0 : ((Real.cos (θ / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hθ
  have hκ : ka θ * (mu θ + (mu θ)⁻¹) = 1 := by rw [two, ka]; field_simp
  have κ0 : ka θ ≠ 0 := fun h => by rw [h, zero_mul] at hκ; exact zero_ne_one hκ
  obtain ⟨q, φ, s, sym, odd, cq, cφ⟩ := exists_convergent hθ hγ hτ hd' hκ
  -- back to the original variable
  have rr : ∀ g : PowerSeries ℂ, PowerSeries.rescale (ka θ)⁻¹ (PowerSeries.rescale (ka θ) g) = g := fun g => by
    ext i; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ κ0, one_pow, one_mul]
  have rr' : ∀ g : PowerSeries ℂ, PowerSeries.rescale (ka θ) (PowerSeries.rescale (ka θ)⁻¹ g) = g := fun g => by
    ext i; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ κ0, one_pow, one_mul]
  refine ⟨PowerSeries.rescale (ka θ) q, ?_, ⟨φ, ⟨fun i hi => ?_, ?_, s.nrm.o (0, 0) (by simp), s.nrm.a, s.nrm.b, ?_⟩, sym, odd, summable_of_nm cφ⟩, ?_⟩
  · obtain ⟨r, hr, a⟩ := summable_of_n1 cq
    refine ⟨r / ‖ka θ‖, by positivity, a.congr fun i => ?_⟩
    have : ‖ka θ‖ ≠ 0 := norm_ne_zero_iff.mpr κ0
    rw [PowerSeries.coeff_rescale, norm_mul, norm_pow, div_pow]; field_simp
  · rw [PowerSeries.coeff_rescale, s.even i hi, mul_zero]
  · rw [PowerSeries.coeff_rescale, s.q0]; simp
  · rw [← EL_eq κ0 μ0 _ s.nrm.o, rr]; exact s.eq
  · intro f' φ' h
    have o : Ord 1 φ' := fun p hp => by
      rw [show p = (0, 0) from Prod.ext (by simp only; omega) (by simp only; omega)]; exact h.z0
    have s' : Sol (ka θ) (mu θ) (PowerSeries.rescale (ka θ)⁻¹ f') φ' :=
      ⟨fun i hi => by rw [PowerSeries.coeff_rescale, h.even i hi, mul_zero], by rw [PowerSeries.coeff_rescale, h.f0]; simp,
        ⟨o, h.z1, h.z2⟩, by rw [EL_eq κ0 μ0 _ o]; exact h.eq⟩
    rw [← q_unique μ0 hκ hγ hd' s s', rr']

/-! ### Reality -/
noncomputable def cj1 : PowerSeries ℂ →+* PowerSeries ℂ := PowerSeries.map (starRingEnd ℂ)
noncomputable def cj : DS →+* DS := MvPowerSeries.map (starRingEnd ℂ)
theorem coeff_cj1 (i : ℕ) (c : PowerSeries ℂ) : coeff i (cj1 c) = starRingEnd ℂ (coeff i c) := PowerSeries.coeff_map _ _ _
theorem cf_cj (F : DS) (p : ℕ × ℕ) : cf (cj F) p = starRingEnd ℂ (cf F p) := by
  rw [cf, cj, MvPowerSeries.coeff_map, cf]
theorem cj_K (c : ℂ) : cj (K c) = K (starRingEnd ℂ c) := ext_cf fun p => by
  rw [cf_cj, cf_K, cf_K]; split_ifs <;> simp
theorem cj_ord {n : ℕ} {F : DS} (h : Ord n F) : Ord n (cj F) := fun p hp => by rw [cf_cj, h p hp, map_zero]
theorem cj_comp (c : PowerSeries ℂ) {G : DS} (o : Ord 1 G) : cj (comp c G) = comp (cj1 c) (cj G) := ext_cf fun p => by
  rw [cf_cj, cf_comp o, cf_comp (cj_ord o), map_sum]
  exact sum_congr rfl fun i _ => by rw [map_mul, coeff_cj1, ← map_pow, cf_cj]
theorem cj_rot (ν : ℂ) (F : DS) : cj (rot ν F) = rot (starRingEnd ℂ ν) (cj F) := ext_cf fun p => by
  rw [cf_cj, cf_rot, cf_rot, cf_cj, map_mul, map_zpow₀]
theorem cj_dd (c : PowerSeries ℂ) : cj1 (dd c) = dd (cj1 c) := by
  ext i; rw [coeff_cj1, coeff_dd, coeff_dd, coeff_cj1, map_mul]; congr 1; simp
theorem cj_two : starRingEnd ℂ 2 = 2 := map_ofNat _ 2
theorem cj_cos : cj1 cosc = cosc := by
  ext i; rw [coeff_cj1, coeff_cosc]; simp [add_comm, cj_two]
theorem cj_sin : cj1 sinc = sinc := by
  ext i; rw [coeff_cj1, coeff_sinc]
  simp only [map_div₀, map_sub, map_mul, map_pow, map_neg, Complex.conj_I, neg_neg, map_natCast, map_ofNat]
  rw [show (-Complex.I) ^ i - Complex.I ^ i = -(Complex.I ^ i - (-Complex.I) ^ i) by ring,
    show 2 * -Complex.I * (i.factorial : ℂ) = -(2 * Complex.I * i.factorial) by ring, neg_div_neg_eq]

theorem EL_inv (lam : ℂ) (f : PowerSeries ℂ) {φ : DS} (o : Ord 1 φ) : EL lam⁻¹ f φ = EL lam f φ := by
  have o1 : Ord 1 (rot lam φ) := o.mult _
  have o2 : Ord 1 (rot lam⁻¹ φ) := o.mult _
  have e : ∀ A B : DS, K (1 / 2) * (A - B) = -(K (1 / 2) * (B - A)) := fun A B => by ring
  rw [EL, EL, inv_inv, add_comm (rot lam φ) φ, e (rot lam φ) φ, comp_cos_neg ((o.sub o1).K _), comp_sin_neg ((o.sub o1).K _),
    add_comm φ (rot lam⁻¹ φ), e φ (rot lam⁻¹ φ), comp_cos_neg ((o2.sub o).K _), comp_sin_neg ((o2.sub o).K _)]
  ring
theorem EL_cj (lam : ℂ) (f : PowerSeries ℂ) {φ : DS} (o : Ord 1 φ) : cj (EL lam f φ) = EL (starRingEnd ℂ lam) (cj1 f) (cj φ) := by
  have h : cj (K (1 / 2)) = K (1 / 2) := by rw [cj_K]; congr 1; simp [cj_two]
  have o1 : Ord 1 (rot lam φ) := o.mult _
  have o2 : Ord 1 (rot lam⁻¹ φ) := o.mult _
  simp only [EL, map_add, map_sub, map_mul, cj_comp _ ((o2.add o).K _), cj_comp _ ((o2.sub o).K _), cj_comp _ ((o.add o1).K _), cj_comp _ ((o.sub o1).K _), cj_rot, cj_dd, cj_cos, cj_sin, h, map_inv₀]

/-- **Main theorem.** Let λ = e^{iθ} satisfy |λ^s - 1| ≥ γ|s|^{-τ} for all integers s ≠ 0. Then the formal series f exists,
is unique, is real and has a positive radius of convergence; the conjugating series φ can be chosen convergent,
odd and symmetric. -/
theorem treschev (θ γ τ : ℝ) (hγ : 0 < γ)
    (hd : ∀ s : ℤ, s ≠ 0 → γ * |(s : ℝ)| ^ (-τ) ≤ ‖Complex.exp (θ * Complex.I) ^ s - 1‖) :
    ∃ f : PowerSeries ℂ,
      (∀ i, (coeff i f).im = 0) ∧
      (∃ r : ℝ, 0 < r ∧ Summable fun i => ‖coeff i f‖ * r ^ i) ∧
      (∃ φ : DS, Formal (Complex.exp (θ * Complex.I)) f φ ∧ (∀ p, cf φ p.swap = cf φ p) ∧ (∀ p, Even (p.1 + p.2) → cf φ p = 0) ∧
        ∃ r : ℝ, 0 < r ∧ Summable fun p : ℕ × ℕ => ‖cf φ p‖ * r ^ (p.1 + p.2)) ∧
      ∀ (f' : PowerSeries ℂ) (φ' : DS), Formal (Complex.exp (θ * Complex.I)) f' φ' → f' = f := by
  obtain ⟨f, a, ⟨φ, h, b⟩, u⟩ := treschev_complex θ γ τ hγ hd
  refine ⟨f, fun i => ?_, a, ⟨φ, h, b⟩, u⟩
  have hl : starRingEnd ℂ (Complex.exp (θ * Complex.I)) = (Complex.exp (θ * Complex.I))⁻¹ :=
    (Complex.inv_eq_conj (Complex.norm_exp_ofReal_mul_I θ)).symm
  have h' : Formal (Complex.exp (θ * Complex.I)) (cj1 f) (cj φ) := by
    refine ⟨fun i hi => by rw [coeff_cj1, h.even i hi, map_zero], by rw [coeff_cj1, h.f0, map_one], by rw [cf_cj, h.z0, map_zero],
      by rw [cf_cj, h.z1, map_one], by rw [cf_cj, h.z2, map_one], ?_⟩
    have o : Ord 1 φ := fun p hp => by
      rw [show p = (0, 0) from Prod.ext (by simp only; omega) (by simp only; omega)]; exact h.z0
    have := EL_cj (Complex.exp (θ * Complex.I)) f o
    rwa [h.eq, map_zero, hl, EL_inv _ _ (cj_ord o), eq_comm] at this
  have := congrArg (coeff i) (u _ _ h')
  rw [coeff_cj1] at this
  exact Complex.conj_eq_iff_im.mp this

end Treschev
