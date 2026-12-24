import Treschev.Implicit
set_option linter.deprecated false

/-! # Passage to the next step: all hypotheses survive, with a small additive loss. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-- All hypotheses on (q,φ) at radius ρ with one common defect t. -/
structure St (θ : ℝ) (N0 : ℕ) (K1 : ℝ) (h0 w0 : ℂ) (q : PowerSeries ℂ) (φ : DS) (ρ t : ℝ) : Prop where
  sym : Sym φ
  odd : OddS φ
  one : cf φ (1, 0) = 1
  qe : EvenQ q
  pos : 0 < ρ
  t0 : 0 ≤ t
  z : wz ρ (zS φ θ) ≤ ENNReal.ofReal t
  c : we ρ (eS φ θ) ≤ ENNReal.ofReal t
  dv : n1 ρ (dd (vS φ θ) - 1) ≤ ENNReal.ofReal t
  f : nm ρ φ ≤ ENNReal.ofReal t
  fz : nm ρ (dz φ - 1) ≤ ENNReal.ofReal t
  qK : n1 ρ (PowerSeries.subst (vS φ θ) q) ≤ ENNReal.ofReal (K1 + t)
  h : nm ρ (hh (ka θ) (mu θ) q φ - K h0) ≤ ENNReal.ofReal t
  w : nm ρ (Wr (mu θ * mu θ) (hh (ka θ) (mu θ) q φ) (dz φ) (dw φ) - K w0) ≤ ENNReal.ofReal t
  ord : Ord N0 (EE (ka θ) (mu θ) q φ)

variable {θ K1 ρ t : ℝ} {N0 : ℕ} {h0 w0 : ℂ} {q : PowerSeries ℂ} {φ : DS}

theorem mu_norm : ‖mu θ‖ = 1 := by rw [mu]; exact Complex.norm_exp_ofReal_mul_I _

theorem St.good (s : St θ N0 K1 h0 w0 q φ ρ t) (hθ : Real.cos (θ / 2) ≠ 0) (hK : 0 ≤ K1) (h00 : h0 ≠ 0) (w00 : w0 ≠ 0)
    (t1 : 400 * t ≤ 1) (t2 : 4 * t ≤ ‖h0‖) (t3 : 4 * t ≤ ‖w0‖) {r : ℝ} (hr : r ≤ ρ) :
    Good (ka θ) (mu θ) (vS φ θ) (zS φ θ) q φ ρ t (K1 + 1) h0 w0 r := by
  have le : ∀ {x y : ℝ}, x ≤ y → ENNReal.ofReal x ≤ ENNReal.ofReal y := ENNReal.ofReal_le_ofReal
  exact good_of_phi φ θ hθ s.sym s.odd s.one s.qe s.pos s.t0 t1 s.z s.c (s.dv.trans (le (by linarith)))
    (s.f.trans (le (by linarith))) (s.fz.trans (le (by linarith))) (by linarith) (s.qK.trans (le (by linarith))) h00 w00
    ((nm_mono ρ hr _).trans (s.h.trans (le (by linarith)))) ((nm_mono ρ hr _).trans (s.w.trans (le (by linarith))))

theorem mS_add (φ u : DS) : mS (φ + u) θ = mS φ θ + mS u θ := by rw [← mm_eq, ← mm_eq, ← mm_eq, mm_add]
theorem vS_add (φ u : DS) : vS (φ + u) θ = vS φ θ + vS u θ := by
  ext N; rw [map_add, vS, vS, vS, coeff_mk, coeff_mk, coeff_mk, mS_add, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => cf_add _ _ _
theorem n1_vS (u : DS) {r U : ℝ} (hU : 0 ≤ U) (h : nm r u ≤ ENNReal.ofReal U) : n1 r (vS u θ) ≤ ENNReal.ofReal (‖ka θ‖ * U) := by
  have := n1_dgs r (mS u θ); rw [← mm_eq] at this
  refine le_trans (le_of_eq ?_) (this.trans (nm_mm mu_norm hU h)); rw [mm_eq]; rfl
theorem dd_add (a b : PowerSeries ℂ) : dd (a + b) = dd a + dd b := by unfold dd; exact map_add _ _ _

theorem prod_diff {r X Y dx dy : ℝ} {x x' y y' : DS} (nx : nm r x ≤ ENNReal.ofReal X) (ny : nm r y' ≤ ENNReal.ofReal Y)
    (hx : nm r (x' - x) ≤ ENNReal.ofReal dx) (hy : nm r (y' - y) ≤ ENNReal.ofReal dy) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y)
    (d1 : 0 ≤ dx) (d2 : 0 ≤ dy) : nm r (x' * y' - x * y) ≤ ENNReal.ofReal (dx * Y + X * dy) := by
  rw [show x' * y' - x * y = (x' - x) * y' + x * (y' - y) by ring]
  exact badd (bmul hx ny d1) (bmul nx hy X0) (by positivity) (by positivity)

theorem E_incr_ord {κ μ : ℂ} {u : DS} (hφ : Ord 1 φ) (hu : Ord 1 u) {n : ℕ} (h : Ord n u) :
    Ord n (EE κ μ q (φ + u) - EE κ μ q φ) := by
  have oα : Ord n (mm κ μ u) := ((h.mult _).add (h.mult _)).K _
  have oβ : Ord n (dm μ u) := ((h.mult _).sub (h.mult _)).K _
  have Q : ∀ c, Ord n (QQ κ μ (φ + u) c - QQ κ μ φ c) := fun c => by
    rw [QQ, QQ, mm_add]; exact comp_incr_ord (mm_ord hφ) (mm_ord hu) oα
  have C : Ord n (CC μ (φ + u) - CC μ φ) := by rw [CC, CC, dm_add]; exact comp_incr_ord (dm_ord hφ) (dm_ord hu) oβ
  have S : Ord n (SS μ (φ + u) - SS μ φ) := by rw [SS, SS, dm_add]; exact comp_incr_ord (dm_ord hφ) (dm_ord hu) oβ
  have p1 := ((Q (dd q)).congr_mul C).mull (kk κ)
  have p2 := ((Q q).congr_mul S).mull ll
  have a : Ord n (Ya κ μ q (φ + u) - Ya κ μ q φ) := by
    have := p1.sub p2; convert this using 1; rw [Ya, Ya]; ring
  have b : Ord n (Yb κ μ q (φ + u) - Yb κ μ q φ) := by
    have := p1.add p2; convert this using 1; rw [Yb, Yb]; ring
  have := (a.mult (fun p => μ ^ ((p.1 : ℤ) - p.2))).add (b.mult (fun p => μ⁻¹ ^ ((p.1 : ℤ) - p.2)))
  convert this using 1
  refine ext_cf fun p => ?_
  simp only [EE, cf_sub, cf_add, cf_rot, cf_mult]; ring

theorem E_dq_ord (hφ : Ord 1 φ) {κ μ : ℂ} {dq : PowerSeries ℂ} {n : ℕ} (c0 : ∀ i < n + 1, coeff i dq = 0) : Ord n (EE κ μ dq φ) := by
  have low : ∀ (c : PowerSeries ℂ) (N : ℕ), (∀ i < N, coeff i c = 0) → Ord N (comp c (mm κ μ φ)) := fun c N hc p hp => by
    rw [cf_comp (mm_ord hφ)]
    refine sum_eq_zero fun i hi => ?_
    rw [hc i (by have := mem_range.mp hi; omega), zero_mul]
  have o0 : Ord n (QQ κ μ φ dq) := low _ _ fun i hi => c0 i (by omega)
  have o1 : Ord n (QQ κ μ φ (dd dq)) := low _ _ fun i hi => by rw [coeff_dd, c0 _ (by omega), zero_mul]
  have oa : Ord n (Ya κ μ dq φ) := ((o1.mull _).mulr _).sub ((o0.mull _).mulr _)
  have ob : Ord n (Yb κ μ dq φ) := ((o1.mull _).mulr _).add ((o0.mull _).mulr _)
  exact (oa.mult _).add (ob.mult _)

/-- first-order change of ∂₁₂S under φ → φ+u -/
theorem h_incr {κ μ : ℂ} {u : DS} {r A R U : ℝ} (hμ : ‖μ‖ = 1) (hφ : Ord 1 φ) (hu : Ord 1 u) (hA : 0 ≤ A) (hR : 0 < R)
    (hR1 : R ≤ 1) (T : Tay r A R q (mm κ μ φ)) (nd : nm r (dm μ φ) ≤ ENNReal.ofReal 1) (hU : 0 ≤ U)
    (nu : nm r u ≤ ENNReal.ofReal U) (hs : (‖κ‖ + 1) * U ≤ R / 8) :
    nm r (hh κ μ q (φ + u) - hh κ μ q φ) ≤
      ENNReal.ofReal ((12 * ‖κ‖ ^ 2 * (A / R ^ 2) + 6 * A) * (4 * ((‖κ‖ + 1) * U) / R)) := by
  have μ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have k0 := norm_nonneg κ
  set V := (‖κ‖ + 1) * U with hV
  have V0 : 0 ≤ V := by positivity
  set s := 4 * V / R with hs'
  have s0 : 0 ≤ s := by positivity
  have s1 : s ≤ 1 := by rw [hs', div_le_one hR]; linarith
  have nα : nm r (mm κ μ u) ≤ ENNReal.ofReal V := (nm_mm hμ hU nu).trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  have nβ : nm r (dm μ u) ≤ ENNReal.ofReal V := (nm_dm hμ hU nu).trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  have tc := tay_exp (dm_ord hφ) nd _ cos_coef
  have T2 := (T.deriv hA hR).deriv (by positivity) (by positivity)
  have a := (rem_bounds (mm_ord hφ) (mm_ord hu) hA hR T V0 nα (by linarith) (s := s) (by rw [hs']; gcongr; linarith)).1
  have b := (rem_bounds (mm_ord hφ) (mm_ord hu) (by positivity) (by positivity) T2 V0 nα (by linarith) (s := s)
    (le_of_eq (by rw [hs']; field_simp; norm_num))).1
  have c := (rem_bounds (dm_ord hφ) (dm_ord hu) (by norm_num) one_pos tc V0 nβ (by linarith) (s := s)
    (by rw [hs', div_one, le_div_iff₀ hR]; nlinarith)).1
  have nC : nm r (comp cosc (dm μ φ + dm μ u)) ≤ ENNReal.ofReal 9 := by
    rw [show comp cosc (dm μ φ + dm μ u) = comp cosc (dm μ φ) + (comp cosc (dm μ φ + dm μ u) - comp cosc (dm μ φ)) by ring]
    exact (badd tc.zero c (by norm_num) (by positivity)).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have p0 := prod_diff T.zero nC a c hA (by norm_num) (by positivity) (by positivity)
  have p2 := prod_diff T2.zero nC b c (by positivity) (by norm_num) (by positivity) (by positivity)
  have k := kb (κ := κ) (r := r)
  have l := lb (r := r)
  have e : Hab κ μ q (φ + u) - Hab κ μ q φ = kk κ * kk κ *
      (comp (dd (dd q)) (mm κ μ φ + mm κ μ u) * comp cosc (dm μ φ + dm μ u) - comp (dd (dd q)) (mm κ μ φ) * comp cosc (dm μ φ)) +
      ll * ll * (comp q (mm κ μ φ + mm κ μ u) * comp cosc (dm μ φ + dm μ u) - comp q (mm κ μ φ) * comp cosc (dm μ φ)) := by
    rw [Hab, Hab, QQ, QQ, QQ, QQ, CC, CC, mm_add, dm_add]; ring
  rw [hh, hh, ← (hom_rot μ0).sub, e]
  refine (nm_rot r hμ _).trans ((badd (bmul (bmul k k (by positivity)) p2 (by positivity))
    (bmul (bmul l l (by positivity)) p0 (by positivity)) (by positivity) (by positivity)).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  field_simp; ring

theorem W_incr {lam : ℂ} (hl : ‖lam‖ = 1) {r H d Δ : ℝ} {h h' a a' b b' : DS} (H0 : 0 ≤ H) (d0 : 0 ≤ d) (D0 : 0 ≤ Δ)
    (nh : nm r h' ≤ ENNReal.ofReal H) (dh : nm r (h' - h) ≤ ENNReal.ofReal Δ)
    (na : nm r a ≤ ENNReal.ofReal (3 / 2)) (nb : nm r b ≤ ENNReal.ofReal (3 / 2)) (nb' : nm r b' ≤ ENNReal.ofReal 2)
    (da : nm r (a' - a) ≤ ENNReal.ofReal d) (db : nm r (b' - b) ≤ ENNReal.ofReal d) :
    nm r (Wr lam h' a' b' - Wr lam h a b) ≤ ENNReal.ofReal (H * (8 * d) + 9 / 2 * Δ) := by
  have l0 : lam ≠ 0 := by rintro rfl; simp at hl
  have li : ‖lam⁻¹‖ = 1 := by rw [norm_inv, hl, inv_one]
  have R : ∀ {X : DS} {x : ℝ}, nm r X ≤ ENNReal.ofReal x → nm r (rot lam X) ≤ ENNReal.ofReal x := fun h => (nm_rot r hl _).trans h
  have hs := (hom_rot l0).sub
  have p1 := prod_diff na (R nb') da (by rw [← hs]; exact R db) (by norm_num) (by norm_num) d0 d0
  have p2 := prod_diff (R na) nb' (by rw [← hs]; exact R da) db (by norm_num) (by norm_num) d0 d0
  have s1 := bmul nh (bsub (bK li.le p1 zero_le_one) (bK hl.le p2 zero_le_one) (by positivity) (by positivity)) H0
  have s2 := bmul dh (bsub (bK li.le (bmul na (R nb) (by norm_num)) zero_le_one)
    (bK hl.le (bmul (R na) nb (by norm_num)) zero_le_one) (by norm_num) (by norm_num)) D0
  have e : Wr lam h' a' b' - Wr lam h a b =
      h' * (K lam⁻¹ * (a' * rot lam b' - a * rot lam b) - K lam * (rot lam a' * b' - rot lam a * b)) +
      (h' - h) * (K lam⁻¹ * (a * rot lam b) - K lam * (rot lam a * b)) := by rw [Wr, Wr]; ring
  rw [e]
  refine (badd s1 s2 (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  have : 0 ≤ H * d := by positivity
  nlinarith

/-- Stability of ζ (Lemma 3), at three smaller radii. -/
theorem zeta_stable {u : DS} {r δ ω k x y : ℝ} (hk : k = ‖ka θ‖) (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy : y = δ⁻¹) (hx : 1 / r ≤ 3 * x) (x0 : 0 < x)
    (ad : Adapted (zS φ θ) (CC (mu θ) φ) r t) (t1 : 400 * t ≤ 1) (zo : Ord 1 (zS φ θ)) (zo' : Ord 1 (zS (φ + u) θ))
    (vz : comp (vS φ θ) (zS φ θ) = mm (ka θ) (mu θ) φ) (vz' : comp (vS (φ + u) θ) (zS (φ + u) θ) = mm (ka θ) (mu θ) (φ + u))
    (v0 : coeff 0 (vS φ θ) = 0) (nf : nm r φ ≤ ENNReal.ofReal 1) (hω : 0 ≤ ω) (nu : nm r u ≤ ENNReal.ofReal ω) (ω1 : ω ≤ 1)
    (dV : n1 (r * Real.exp (-δ)) (dd (vS (φ + u) θ) - 1) ≤ ENNReal.ofReal (1 / 2))
    (s1 : 25920 * k * (x * y ^ 5 * ω) ≤ 1) (s2 : 256 * 26244 * 80 * k ^ 2 * (x ^ 2 * y ^ 10 * ω) ≤ 1) :
    nm (r * Real.exp (-δ) * Real.exp (-δ)) (zS (φ + u) θ - zS φ θ) ≤ ENNReal.ofReal (80 * y ^ 4 * (k * ω)) := by
  have k0 : 0 ≤ k := by rw [hk]; exact norm_nonneg _
  have y0 : 0 < y := by rw [hy]; positivity
  have y1 : 1 ≤ y := by rw [hy]; exact one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩
  have eδ : δ = 1 / y := by rw [hy]; simp
  have E1 : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have E0 := Real.exp_pos (-δ)
  set E := Real.exp (-δ)
  have r6 : 0 < r * E := by positivity
  have l6 : r * E ≤ r := mul_le_of_le_one_right hr.le E1
  have l7 : r * E * E ≤ r * E := mul_le_of_le_one_right r6.le E1
  have ad6 := ad.mono r6 l6
  have t4 : t ≤ 1 / 4 := by linarith
  set V := vS (φ + u) θ with hV
  obtain ⟨iv, hi, ni⟩ := n1_inv _ dV
  have d4 : 4 / δ ^ 2 = 4 * y ^ 2 := by rw [eδ]; field_simp
  have nI := (comp_zeta zo ad6 t4 hδ hδ1 iv).trans (mul_le_mul' le_rfl ni)
  rw [← ENNReal.ofReal_mul (by positivity), d4] at nI
  have hI : comp (dd V) (zS φ θ) * comp iv (zS φ θ) = 1 := by rw [← comp_mul zo, hi, comp_one zo]
  have nw := n1_vS (θ := θ) u hω nu
  rw [← hk] at nw
  have cw := (comp_zeta zo ad6 t4 hδ hδ1 (vS u θ)).trans (mul_le_mul' le_rfl ((n1_mono l6 _).trans nw))
  rw [← ENNReal.ofReal_mul (by positivity), d4] at cw
  have nmu := nm_mm (κ := ka θ) (mu_norm (θ := θ)) hω ((nm_mono r (l7.trans l6) u).trans nu)
  rw [← hk] at nmu
  have ha : nm (r * E * E) (mm (ka θ) (mu θ) (φ + u) - comp V (zS φ θ)) ≤ ENNReal.ofReal (5 * y ^ 2 * (k * ω)) := by
    rw [mm_add, hV, vS_add, comp_add zo, vz,
      show mm (ka θ) (mu θ) φ + mm (ka θ) (mu θ) u - (mm (ka θ) (mu θ) φ + comp (vS u θ) (zS φ θ)) =
        mm (ka θ) (mu θ) u - comp (vS u θ) (zS φ θ) by ring]
    refine (bsub nmu cw (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have : k * ω ≤ y ^ 2 * (k * ω) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ y1)
    linarith
  have nV : n1 r (PowerSeries.subst (X : PowerSeries ℂ) V) ≤ ENNReal.ofReal (2 * k) := by
    rw [show PowerSeries.subst (X : PowerSeries ℂ) V = V from X_subst V]
    have := n1_vS (θ := θ) (φ + u) (by linarith : (0 : ℝ) ≤ 1 + ω) (badd nf nu zero_le_one hω)
    rw [← hk] at this
    exact this.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  have T := tay_of_adapted ad t4 hδ hδ1 (B := 2 * k) (by positivity) V X (by simp) zo
    (by rw [show dd (X : PowerSeries ℂ) = 1 by unfold dd; exact derivative_X, sub_self]; simp [n1]) nV
  rw [comp_X zo, d4] at T
  set R := r * δ / 54 with hR
  have R0 : 0 < R := by positivity
  have iR : 1 / R ≤ 162 * x * y := by
    have : 1 / R = 54 * (1 / r) * y := by rw [hR, eδ]; field_simp
    rw [this]; calc _ ≤ 54 * (3 * x) * y := by gcongr
      _ = _ := by ring
  set Y := 80 * y ^ 4 * (k * ω) with hY
  have Y0 : 0 ≤ Y := by positivity
  have yR : Y / R ≤ 162 * x * y * Y := by rw [div_eq_mul_one_div, mul_comm]; gcongr
  refine implicit_bound (α := 5 * y ^ 2 * (k * ω)) (β := 4 * y ^ 2 * 2) zo zo' hI (by positivity) nI vz' (by positivity) ha
    (by positivity) R0 T Y0 ?_ (le_of_eq (by rw [hY]; ring)) ?_
  · have : Y / R ≤ 1 / 2 := yR.trans (by
      calc _ = (25920 * k * (x * y ^ 5 * ω)) / 2 := by rw [hY]; ring
        _ ≤ _ := by linarith)
    rw [div_le_iff₀ R0] at this; linarith
  · have q0 : 0 ≤ Y / R := by positivity
    calc 4 * y ^ 2 * 2 * (2 * (4 * y ^ 2 * (2 * k)) * (Y / R) ^ 2) ≤
          4 * y ^ 2 * 2 * (2 * (4 * y ^ 2 * (2 * k)) * (162 * x * y * Y) ^ 2) := by gcongr
      _ = (256 * 26244 * 80 * k ^ 2 * (x ^ 2 * y ^ 10 * ω)) * (Y / 2) := by rw [hY]; ring
      _ ≤ 1 * (Y / 2) := by gcongr
      _ = Y / 2 := one_mul _

end Treschev
