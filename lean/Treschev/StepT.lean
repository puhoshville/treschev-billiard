import Treschev.StepE
set_option linter.deprecated false

/-! Proposition 2, part III: E(q,φ+u) = E(q,φ) + L u + O(u²), and crude bounds for E and h. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

theorem tay_exp {r : ℝ} {G : DS} (hG : nm r G ≤ ENNReal.ofReal 1) (c : PowerSeries ℂ)
    (hc : ∀ i, ‖coeff i c‖ ≤ 1 / i.factorial) : Tay r 3 1 c G := fun k => by
  have cb : ∀ i, ‖coeff i (dd^[k] c)‖ ≤ 1 / i.factorial := fun i => by
    have f1 : (0 : ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
    have f2 : (0 : ℝ) < (i + k).factorial := by exact_mod_cast (i + k).factorial_pos
    rw [coeff_iter, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have e : ((i + k).choose k : ℝ) * k.factorial * i.factorial = (i + k).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k i)
      rw [Nat.add_sub_cancel] at this; exact_mod_cast this
    calc _ ≤ (k.factorial : ℝ) * ((i + k).choose k) * (1 / (i + k).factorial) := by gcongr; exact hc _
      _ = 1 / i.factorial := by
        have f3 : (0 : ℝ) < (i + k).choose k := by exact_mod_cast Nat.choose_pos (Nat.le_add_left k i)
        have f4 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
        rw [← e, mul_one_div, div_eq_div_iff (by positivity) f1.ne']; ring
  have gp : ∀ i, nm r (G ^ i) ≤ 1 := fun i => by
    induction i with
    | zero => rw [pow_zero, ← K_one, nm_K]; simp
    | succ i ih =>
      rw [pow_succ]; refine (nm_mul r _ _).trans ?_
      calc _ ≤ (1 : ℝ≥0∞) * 1 := mul_le_mul' ih (by simpa using hG)
        _ = 1 := one_mul 1
  refine (comp_norm r _ G).trans ?_
  calc _ ≤ ∑' i : ℕ, ENNReal.ofReal (1 / i.factorial) := ENNReal.tsum_le_tsum fun i => by
        calc _ ≤ ENNReal.ofReal (1 / i.factorial) * 1 := by
              refine mul_le_mul' ?_ (gp i); rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (cb i)
          _ = _ := mul_one _
    _ = ENNReal.ofReal (Real.exp 1) := by
        have s : Summable fun i : ℕ => (1 : ℝ) / i.factorial := by simpa using Real.summable_pow_div_factorial 1
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) s, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        simp
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
        rw [one_pow, div_one]; linarith [Real.exp_one_lt_d9]

theorem cos_coef (i : ℕ) : ‖coeff i cosc‖ ≤ 1 / i.factorial := by
  have f1 : (0 : ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
  rw [cosc, coeff_mk, norm_div, norm_mul, Complex.norm_natCast, div_le_div_iff₀ (by simpa using f1) f1]
  have : ‖Complex.I ^ i + (-Complex.I) ^ i‖ ≤ 2 := (norm_add_le _ _).trans (by simp [norm_pow]; norm_num)
  simp; nlinarith
theorem sin_coef (i : ℕ) : ‖coeff i sinc‖ ≤ 1 / i.factorial := by
  have f1 : (0 : ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
  rw [sinc, coeff_mk, norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one,
    div_le_div_iff₀ (by simpa using f1) f1]
  have : ‖Complex.I ^ i - (-Complex.I) ^ i‖ ≤ 2 := (norm_sub_le _ _).trans (by simp [norm_pow]; norm_num)
  simp; nlinarith

theorem Tay.zero {r A R} {c} {G : DS} (h : Tay r A R c G) : nm r (comp c G) ≤ ENNReal.ofReal A := by
  have := h 0; simpa using this

/-- First and second order remainders. -/
theorem rem_bounds {r A R y : ℝ} {c} {G η : DS} (hG : Ord 1 G) (hη : Ord 1 η) (hA : 0 ≤ A) (hR : 0 < R)
    (h : Tay r A R c G) (hy : 0 ≤ y) (hn : nm r η ≤ ENNReal.ofReal y) (hy2 : y ≤ R / 2) {s : ℝ} (hs : y / R ≤ s) :
    nm r (comp c (G + η) - comp c G) ≤ ENNReal.ofReal (2 * A * s) ∧
    nm r (comp c (G + η) - comp c G - comp (dd c) G * η) ≤ ENNReal.ofReal (2 * A * s ^ 2) := by
  have z0 : 0 ≤ y / R := by positivity
  have a := taylor_bound hG hη hA hR h hy hn hy2 1
  have b := taylor_bound hG hη hA hR h hy hn hy2 2
  have t0 : tay c G η 0 = comp c G := by simp [tay, K_one]
  have t1 : tay c G η 1 = comp (dd c) G * η := by simp [tay, K_one]
  rw [sum_range_one, t0] at a
  rw [sum_range_succ, sum_range_one, t0, t1, ← sub_sub] at b
  exact ⟨a.trans (ENNReal.ofReal_le_ofReal (by rw [pow_one]; gcongr)), b.trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩

theorem prod_rem {r A s : ℝ} {x x' x1 y y' y1 : DS} (hA : 0 ≤ A) (hs : 0 ≤ s)
    (nx : nm r x ≤ ENNReal.ofReal A) (ny : nm r y ≤ ENNReal.ofReal 3)
    (dx : nm r (x' - x) ≤ ENNReal.ofReal (2 * A * s)) (dy : nm r (y' - y) ≤ ENNReal.ofReal (2 * 3 * s))
    (rx : nm r (x' - x - x1) ≤ ENNReal.ofReal (2 * A * s ^ 2)) (ry : nm r (y' - y - y1) ≤ ENNReal.ofReal (2 * 3 * s ^ 2)) :
    nm r (x' * y' - x * y - x1 * y - x * y1) ≤ ENNReal.ofReal (24 * A * s ^ 2) := by
  have e : x' * y' - x * y - x1 * y - x * y1 = (x' - x) * (y' - y) + (x' - x - x1) * y + x * (y' - y - y1) := by ring
  rw [e]
  exact (badd (badd (bmul dx dy (by positivity)) (bmul rx ny (by positivity)) (by positivity) (by positivity))
    (bmul nx ry hA) (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))

variable {κ μ : ℂ} {q : PowerSeries ℂ} {φ u : DS} {r A R : ℝ}

theorem mm_add : mm κ μ (φ + u) = mm κ μ φ + mm κ μ u := by rw [mm, rot_add, rot_add, mm, mm]; ring
theorem dm_add : dm μ (φ + u) = dm μ φ + dm μ u := by rw [dm, rot_add, rot_add, dm, dm]; ring
theorem nm_mm (hμ : ‖μ‖ = 1) {U : ℝ} (hU : 0 ≤ U) (h : nm r u ≤ ENNReal.ofReal U) : nm r (mm κ μ u) ≤ ENNReal.ofReal (‖κ‖ * U) := by
  have hi : ‖μ⁻¹‖ = 1 := by rw [norm_inv, hμ, inv_one]
  refine (bK (x := ‖κ‖ / 2) (by simp) (badd ((nm_rot r hi u).trans h) ((nm_rot r hμ u).trans h) hU hU) (by positivity)).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
theorem nm_dm (hμ : ‖μ‖ = 1) {U : ℝ} (hU : 0 ≤ U) (h : nm r u ≤ ENNReal.ofReal U) : nm r (dm μ u) ≤ ENNReal.ofReal U := by
  have hi : ‖μ⁻¹‖ = 1 := by rw [norm_inv, hμ, inv_one]
  refine (bK (x := 1 / 2) (by simp) (bsub ((nm_rot r hi u).trans h) ((nm_rot r hμ u).trans h) hU hU) (by positivity)).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))

section bounds
variable (hμ : ‖μ‖ = 1) (hA : 0 ≤ A) (hR : 0 < R) (hq : Tay r A R q (mm κ μ φ)) (hd : nm r (dm μ φ) ≤ ENNReal.ofReal 1)
include hμ hA hR hq hd

omit hμ hA hR hq hd in
theorem kb : nm r (kk κ) ≤ ENNReal.ofReal (‖κ‖ / 2) := by rw [kk, nm_K, ← ofReal_norm]; simp
omit hμ hA hR hq hd in
theorem lb : nm r ll ≤ ENNReal.ofReal (1 / 2) := by rw [ll, nm_K, ← ofReal_norm]; simp

theorem E_bound : nm r (EE κ μ q φ) ≤ ENNReal.ofReal (3 * (‖κ‖ * (A / R) + A)) := by
  have hi : ‖μ⁻¹‖ = 1 := by rw [norm_inv, hμ, inv_one]
  have k := kb (κ := κ) (r := r)
  have l := lb (r := r)
  have c := (tay_exp hd _ cos_coef).zero
  have s := (tay_exp hd _ sin_coef).zero
  have q1 := (hq.deriv hA hR).zero
  have t1 := bmul (bmul k q1 (by positivity)) c (by positivity)
  have t2 := bmul (bmul l hq.zero (by positivity)) s (by positivity)
  have ya := bsub t1 t2 (by positivity) (by positivity)
  have yb := badd t1 t2 (by positivity) (by positivity)
  exact (badd ((nm_rot r hμ _).trans ya) ((nm_rot r hi _).trans yb) (by positivity) (by positivity)).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))

theorem h_bound : nm r (hh κ μ q φ) ≤ ENNReal.ofReal (3 * (‖κ‖ ^ 2 * (A / R ^ 2) + A)) := by
  have k := kb (κ := κ) (r := r)
  have l := lb (r := r)
  have c := (tay_exp hd _ cos_coef).zero
  have q2 := hq 2
  have t1 := bmul (bmul (bmul k k (by positivity)) q2 (by positivity)) c (by positivity)
  have t2 := bmul (bmul (bmul l l (by positivity)) hq.zero (by positivity)) c (by positivity)
  refine (nm_rot r hμ _).trans ((badd t1 t2 (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
  have y1 : 0 ≤ ‖κ‖ ^ 2 * (A / R ^ 2) := by positivity
  calc _ = 3 / 2 * (‖κ‖ ^ 2 * (A / R ^ 2)) + 3 / 4 * A := by simp [Nat.factorial]; ring
    _ ≤ _ := by linarith

/-- **Proposition 2, part III.** Quadratic Taylor remainder. -/
theorem taylor_E (hφ : Ord 1 φ) (hu : Ord 1 u) {U : ℝ} (hU : 0 ≤ U) (nu : nm r u ≤ ENNReal.ofReal U) (hR1 : R ≤ 1)
    (hs : (‖κ‖ + 1) * U ≤ R / 4) :
    nm r (EE κ μ q (φ + u) - EE κ μ q φ - Lop (μ * μ) (hh κ μ q φ) (BB κ μ q φ) u) ≤
      ENNReal.ofReal (24 * (‖κ‖ * (A / R) + A) * (2 * ((‖κ‖ + 1) * U) / R) ^ 2) := by
  have hi : ‖μ⁻¹‖ = 1 := by rw [norm_inv, hμ, inv_one]
  have μ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have k := kb (κ := κ) (r := r)
  have l := lb (r := r)
  set V := (‖κ‖ + 1) * U with hV
  set s := 2 * V / R with hsd
  have κ0 := norm_nonneg κ
  have V0 : 0 ≤ V := by positivity
  have s0 : 0 ≤ s := by positivity
  have nα : nm r (mm κ μ u) ≤ ENNReal.ofReal V := (nm_mm hμ hU nu).trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  have nβ : nm r (dm μ u) ≤ ENNReal.ofReal V := (nm_dm hμ hU nu).trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  have om := mm_ord (κ := κ) (μ := μ) hφ
  have od := dm_ord (μ := μ) hφ
  have om' := mm_ord (κ := κ) (μ := μ) hu
  have od' := dm_ord (μ := μ) hu
  have sq : V / R ≤ s := by rw [hsd]; gcongr; linarith
  have sq1 : V / (R / 2) ≤ s := le_of_eq (by rw [hsd]; field_simp)
  have sc : V / 1 ≤ s := by
    rw [hsd, div_one, le_div_iff₀ hR]; nlinarith
  have tc := tay_exp hd _ cos_coef
  have ts := tay_exp hd _ sin_coef
  have tq1 := hq.deriv hA hR
  obtain ⟨a1, a2⟩ := rem_bounds om om' hA hR hq V0 nα (by linarith) sq
  obtain ⟨b1, b2⟩ := rem_bounds om om' (by positivity) (by positivity) tq1 V0 nα (by linarith) sq1
  obtain ⟨c1, c2⟩ := rem_bounds od od' (by norm_num) one_pos tc V0 nβ (by linarith) sc
  obtain ⟨d1, d2⟩ := rem_bounds od od' (by norm_num) one_pos ts V0 nβ (by linarith) sc
  have p1 := prod_rem (by positivity) s0 tq1.zero tc.zero b1 c1 b2 c2
  have p2 := prod_rem hA s0 hq.zero ts.zero a1 d1 a2 d2
  have q1 := bmul k p1 (by positivity)
  have q2 := bmul l p2 (by positivity)
  have cn : comp (dd cosc) (dm μ φ) = -comp sinc (dm μ φ) := by
    rw [dd_cos]; exact comp_neg hφ der_Dw _ _
  have ea : Ya κ μ q (φ + u) - Ya κ μ q φ - (Haa κ μ q φ * rot μ⁻¹ u + Hab κ μ q φ * rot μ u) =
      kk κ * (comp (dd q) (mm κ μ φ + mm κ μ u) * comp cosc (dm μ φ + dm μ u) - comp (dd q) (mm κ μ φ) * comp cosc (dm μ φ) -
        comp (dd (dd q)) (mm κ μ φ) * mm κ μ u * comp cosc (dm μ φ) -
        comp (dd q) (mm κ μ φ) * (comp (dd cosc) (dm μ φ) * dm μ u)) -
      ll * (comp q (mm κ μ φ + mm κ μ u) * comp sinc (dm μ φ + dm μ u) - comp q (mm κ μ φ) * comp sinc (dm μ φ) -
        comp (dd q) (mm κ μ φ) * mm κ μ u * comp sinc (dm μ φ) -
        comp q (mm κ μ φ) * (comp (dd sinc) (dm μ φ) * dm μ u)) := by
    rw [cn, dd_sin]
    simp only [Ya, Haa, Hab, QQ, CC, SS, mm_add, dm_add]
    rw [show mm κ μ u = kk κ * (rot μ⁻¹ u + rot μ u) from rfl, show dm μ u = ll * (rot μ⁻¹ u - rot μ u) from rfl]
    ring
  have eb : Yb κ μ q (φ + u) - Yb κ μ q φ - (Hab κ μ q φ * rot μ⁻¹ u + Hbb κ μ q φ * rot μ u) =
      kk κ * (comp (dd q) (mm κ μ φ + mm κ μ u) * comp cosc (dm μ φ + dm μ u) - comp (dd q) (mm κ μ φ) * comp cosc (dm μ φ) -
        comp (dd (dd q)) (mm κ μ φ) * mm κ μ u * comp cosc (dm μ φ) -
        comp (dd q) (mm κ μ φ) * (comp (dd cosc) (dm μ φ) * dm μ u)) +
      ll * (comp q (mm κ μ φ + mm κ μ u) * comp sinc (dm μ φ + dm μ u) - comp q (mm κ μ φ) * comp sinc (dm μ φ) -
        comp (dd q) (mm κ μ φ) * mm κ μ u * comp sinc (dm μ φ) -
        comp q (mm κ μ φ) * (comp (dd sinc) (dm μ φ) * dm μ u)) := by
    rw [cn, dd_sin]
    simp only [Yb, Hbb, Hab, QQ, CC, SS, mm_add, dm_add]
    rw [show mm κ μ u = kk κ * (rot μ⁻¹ u + rot μ u) from rfl, show dm μ u = ll * (rot μ⁻¹ u - rot μ u) from rfl]
    ring
  have na := bsub q1 q2 (by positivity) (by positivity)
  have nb := badd q1 q2 (by positivity) (by positivity)
  rw [← ea] at na
  rw [← eb] at nb
  have tot : EE κ μ q (φ + u) - EE κ μ q φ - Lop (μ * μ) (hh κ μ q φ) (BB κ μ q φ) u =
      rot μ (Ya κ μ q (φ + u) - Ya κ μ q φ - (Haa κ μ q φ * rot μ⁻¹ u + Hab κ μ q φ * rot μ u)) +
      rot μ⁻¹ (Yb κ μ q (φ + u) - Yb κ μ q φ - (Hab κ μ q φ * rot μ⁻¹ u + Hbb κ μ q φ * rot μ u)) := by
    have hm := hom_rot μ0
    have hm' := hom_rot (inv_ne_zero μ0)
    have e1 : (μ * μ)⁻¹ * μ = μ⁻¹ := by field_simp
    simp only [hm.sub, hm'.sub, hm.add, hm'.add, hm.mul, hm'.mul, rot_rot, mul_inv_cancel₀ μ0, inv_mul_cancel₀ μ0, rot_one']
    rw [Lop, hh, BB, rot_rot, e1, EE, EE, mul_inv]; ring
  rw [tot]
  refine (badd ((nm_rot r hμ _).trans na) ((nm_rot r hi _).trans nb) (by positivity) (by positivity)).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
end bounds

theorem EE_add_q (q dq) : EE κ μ (q + dq) φ = EE κ μ q φ + EE κ μ dq φ := by
  have a : dd (q + dq) = dd q + dd dq := by unfold dd; exact map_add _ _ _
  have b : ∀ c c', QQ κ μ φ (c + c') = QQ κ μ φ c + QQ κ μ φ c' := fun c c' => by
    rw [QQ, QQ, QQ]; exact ext_cf fun p => by simp only [comp, cf_add, cf_ofCf, map_add, add_mul, sum_add_distrib]
  have ya : Ya κ μ (q + dq) φ = Ya κ μ q φ + Ya κ μ dq φ := by simp only [Ya, a, b]; ring
  have yb : Yb κ μ (q + dq) φ = Yb κ μ q φ + Yb κ μ dq φ := by simp only [Yb, a, b]; ring
  rw [EE, ya, yb, rot_add, rot_add, EE, EE]; ring
theorem hh_add_q (q dq) : hh κ μ (q + dq) φ = hh κ μ q φ + hh κ μ dq φ := by
  have a : ∀ q dq : PowerSeries ℂ, dd (q + dq) = dd q + dd dq := fun q dq => by unfold dd; exact map_add _ _ _
  have b : ∀ c c', QQ κ μ φ (c + c') = QQ κ μ φ c + QQ κ μ φ c' := fun c c' => by
    rw [QQ, QQ, QQ]; exact ext_cf fun p => by simp only [comp, cf_add, cf_ofCf, map_add, add_mul, sum_add_distrib]
  have : Hab κ μ (q + dq) φ = Hab κ μ q φ + Hab κ μ dq φ := by simp only [Hab, a, b]; ring
  rw [hh, this, rot_add, hh, hh]
theorem Sf_add_q (q dq) : Sf κ μ (q + dq) φ = Sf κ μ q φ + Sf κ μ dq φ := by
  have b : ∀ c c', QQ κ μ φ (c + c') = QQ κ μ φ c + QQ κ μ φ c' := fun c c' => by
    rw [QQ, QQ, QQ]; exact ext_cf fun p => by simp only [comp, cf_add, cf_ofCf, map_add, add_mul, sum_add_distrib]
  simp only [Sf, b]; ring

end Treschev
