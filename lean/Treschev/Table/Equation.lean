import Treschev.Table.Eval
import Treschev.Final
set_option linter.deprecated false

/-! # The conjugacy equation as an identity between analytic functions -/
open Finset PowerSeries
open scoped ENNReal Topology
namespace Treschev

/-- ∂₂S(a,b) + ∂₁S(b,c) for S(a,b) = F((a+b)/2) cos((a-b)/2), F' the derivative of F -/
noncomputable def Ec (F F' : ℂ → ℂ) (a b c : ℂ) : ℂ :=
  (F' ((a + b) / 2) * Complex.cos ((a - b) / 2) + F ((a + b) / 2) * Complex.sin ((a - b) / 2)) / 2 +
  (F' ((b + c) / 2) * Complex.cos ((b - c) / 2) - F ((b + c) / 2) * Complex.sin ((b - c) / 2)) / 2

theorem Cv.tiny {G : DS} (h : Cv G) (o : Ord 1 G) {s : ℝ} (hs : 0 < s) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ t, 0 < t → t ≤ ρ → nm t G ≤ ENNReal.ofReal s := by
  obtain ⟨r, L, hr, hL, H⟩ := h.evs o
  refine ⟨min r (s / (L + 1)), by positivity, fun t t0 ht => H t t0 (ht.trans (min_le_left _ _)) s ?_⟩
  have : t ≤ s / (L + 1) := ht.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at this
  nlinarith

/-- one of the four terms of the equation -/
theorem term_ev {ρ s : ℝ} (ρ0 : 0 < ρ) {x : ℂ × ℂ} (hx : ‖x‖ ≤ ρ) {u v : PowerSeries ℂ} {G D : DS} (oG : Ord 1 G) (oD : Ord 1 D)
    (nG : nm ρ G ≤ ENNReal.ofReal s) (nD : nm ρ D ≤ ENNReal.ofReal s) (nu : n1 s u ≠ ⊤) (nv : n1 s v ≠ ⊤) :
    nm ρ (K (1 / 2) * comp u G * comp v D) ≠ ⊤ ∧ ev (K (1 / 2) * comp u G * comp v D) x = 1 / 2 * pe u (ev G x) * pe v (ev D x) := by
  have q1 := comp_ne oG nG nu
  have q2 := comp_ne oD nD nv
  have q3 := nm_mul_ne (nm_K_ne (r := ρ) (1 / 2)) q1
  exact ⟨nm_mul_ne q3 q2, by rw [ev_mul ρ0 q3 q2 hx, ev_K_mul, ev_comp ρ0 oG nG nu hx, ev_comp ρ0 oD nD nv hx]⟩

set_option maxHeartbeats 1000000 in
/-- **Equation (1.3) for functions.** -/
theorem EL_ev {lam : ℂ} (hl : ‖lam‖ = 1) {f : PowerSeries ℂ} {φ : DS} (h : EL lam f φ = 0) (o : Ord 1 φ) (cφ : Cv φ) {r : ℝ} (hr : 0 < r)
    (hf : n1 r f ≠ ⊤) : ∃ ρ : ℝ, 0 < ρ ∧ nm ρ φ ≠ ⊤ ∧ ∀ x : ℂ × ℂ, ‖x‖ < ρ →
      Ec (pe f) (pe (dd f)) (ev φ (lam⁻¹ * x.1, lam * x.2)) (ev φ x) (ev φ (lam * x.1, lam⁻¹ * x.2)) = 0 := by
  have l0 : lam ≠ 0 := norm_ne_zero_iff.mp (by rw [hl]; exact one_ne_zero)
  have hl' : ‖lam⁻¹‖ = 1 := by rw [norm_inv, hl, inv_one]
  set s := r / 2 with hs
  have s0 : 0 < s := by positivity
  have hf0 : n1 s f ≠ ⊤ := ne_top_of_le_ne_top hf (n1_mono (by linarith) f)
  have hf1 : n1 s (dd f) ≠ ⊤ := n1_dd_ne s0 (by linarith) hf
  have hc := n1_cos s0.le
  have hsn := n1_sin s0.le
  set G1 := K (1 / 2) * (rot lam⁻¹ φ + φ) with hG1
  set D1 := K (1 / 2) * (rot lam⁻¹ φ - φ) with hD1
  set G2 := K (1 / 2) * (φ + rot lam φ) with hG2
  set D2 := K (1 / 2) * (φ - rot lam φ) with hD2
  have oa : Ord 1 (rot lam⁻¹ φ) := o.mult _
  have ob : Ord 1 (rot lam φ) := o.mult _
  have o1 : Ord 1 G1 := (oa.add o).K _
  have o2 : Ord 1 D1 := (oa.sub o).K _
  have o3 : Ord 1 G2 := (o.add ob).K _
  have o4 : Ord 1 D2 := (o.sub ob).K _
  have ca := cφ.rot hl'
  have cb := cφ.rot hl
  obtain ⟨r1, p1, H1⟩ := ((cv_K _).mul (ca.add cφ)).tiny o1 s0
  obtain ⟨r2, p2, H2⟩ := ((cv_K _).mul (ca.sub cφ)).tiny o2 s0
  obtain ⟨r3, p3, H3⟩ := ((cv_K _).mul (cφ.add cb)).tiny o3 s0
  obtain ⟨r4, p4, H4⟩ := ((cv_K _).mul (cφ.sub cb)).tiny o4 s0
  obtain ⟨r5, p5, H5⟩ := cφ
  set ρ := min r1 (min r2 (min r3 (min r4 r5))) with hρ
  have ρ0 : 0 < ρ := by positivity
  have n1' := H1 ρ ρ0 (min_le_left _ _)
  have n2 := H2 ρ ρ0 ((min_le_right _ _).trans (min_le_left _ _))
  have n3 := H3 ρ ρ0 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have n4 := H4 ρ ρ0 ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have nφ : nm ρ φ ≠ ⊤ := ne_top_of_le_ne_top H5 (nm_mono r5 ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) φ)
  refine ⟨ρ, ρ0, nφ, fun x hx' => ?_⟩
  have hx := hx'.le
  have na : nm ρ (rot lam⁻¹ φ) ≠ ⊤ := ne_top_of_le_ne_top nφ (nm_rot ρ hl' φ)
  have nb : nm ρ (rot lam φ) ≠ ⊤ := ne_top_of_le_ne_top nφ (nm_rot ρ hl φ)
  set a := ev φ (lam⁻¹ * x.1, lam * x.2) with ha
  set b := ev φ x with hb
  set c := ev φ (lam * x.1, lam⁻¹ * x.2) with hc'
  have ea : ev (rot lam⁻¹ φ) x = a := by rw [ev_rot (inv_ne_zero l0), inv_inv]
  have eb : ev (rot lam φ) x = c := ev_rot l0 _ _
  have g1 : ev G1 x = (a + b) / 2 := by rw [hG1, ev_K_mul, ev_add na nφ hx, ea]; ring
  have d1 : ev D1 x = (a - b) / 2 := by rw [hD1, ev_K_mul, ev_sub na nφ hx, ea]; ring
  have g2 : ev G2 x = (b + c) / 2 := by rw [hG2, ev_K_mul, ev_add nφ nb hx, eb]; ring
  have d2 : ev D2 x = (b - c) / 2 := by rw [hD2, ev_K_mul, ev_sub nφ nb hx, eb]; ring
  obtain ⟨A1, B1⟩ := term_ev ρ0 hx o1 o2 n1' n2 hf1 hc
  obtain ⟨A2, B2⟩ := term_ev ρ0 hx o1 o2 n1' n2 hf0 hsn
  obtain ⟨A3, B3⟩ := term_ev ρ0 hx o3 o4 n3 n4 hf1 hc
  obtain ⟨A4, B4⟩ := term_ev ρ0 hx o3 o4 n3 n4 hf0 hsn
  have E := congrArg (fun F => ev F x) h
  simp only [ev_zero] at E
  rw [EL, ev_add (nm_add_ne A1 A2) (nm_sub_ne A3 A4) hx, ev_add A1 A2 hx, ev_sub A3 A4 hx, B1, B2, B3, B4, g1, d1, g2, d2,
    pe_cos, pe_sin, pe_cos, pe_sin] at E
  rw [Ec]; linear_combination E

/-! ### Real coefficients -/
theorem pe_conj {f : PowerSeries ℂ} (hf : ∀ i, (coeff i f).im = 0) (x : ℂ) : pe f (starRingEnd ℂ x) = starRingEnd ℂ (pe f x) := by
  rw [pe, pe, Complex.conj_tsum]
  exact tsum_congr fun i => by rw [map_mul, map_pow, Complex.conj_eq_iff_im.mpr (hf i)]
theorem dd_real {f : PowerSeries ℂ} (hf : ∀ i, (coeff i f).im = 0) (i : ℕ) : (coeff i (dd f)).im = 0 := by
  rw [coeff_dd, Complex.mul_im, hf]; simp
theorem Ec_conj {F F' : ℂ → ℂ} (h : ∀ x, F (starRingEnd ℂ x) = starRingEnd ℂ (F x)) (h' : ∀ x, F' (starRingEnd ℂ x) = starRingEnd ℂ (F' x))
    (a b c : ℂ) : Ec F F' (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) = starRingEnd ℂ (Ec F F' a b c) := by
  have t : starRingEnd ℂ 2 = 2 := map_ofNat _ 2
  have m : ∀ a b : ℂ, (starRingEnd ℂ a + starRingEnd ℂ b) / 2 = starRingEnd ℂ ((a + b) / 2) := fun a b => by rw [map_div₀, map_add, t]
  have d : ∀ a b : ℂ, (starRingEnd ℂ a - starRingEnd ℂ b) / 2 = starRingEnd ℂ ((a - b) / 2) := fun a b => by rw [map_div₀, map_sub, t]
  rw [Ec, Ec, m, m, d, d, h, h, h', h', Complex.cos_conj, Complex.cos_conj, Complex.sin_conj, Complex.sin_conj]
  generalize F' ((a + b) / 2) = x1, F ((a + b) / 2) = x2, F' ((b + c) / 2) = x3, F ((b + c) / 2) = x4, Complex.cos ((a - b) / 2) = x5,
    Complex.cos ((b - c) / 2) = x6, Complex.sin ((a - b) / 2) = x7, Complex.sin ((b - c) / 2) = x8
  simp only [map_add, map_sub, map_mul, map_div₀, t]

/-! ### Local uniqueness -/
theorem inj_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {N : ℂ × E → ℂ} (h : AnalyticAt ℂ N 0) {c : ℂ} (c0 : c ≠ 0)
    (hc : HasDerivAt (fun b => N (b, 0)) c 0) : ∀ᶠ q : (ℂ × ℂ) × E in 𝓝 0, N (q.1.1, q.2) = N (q.1.2, q.2) → q.1.1 = q.1.2 := by
  have H := h.hasStrictFDerivAt
  set L := fderiv ℂ N 0
  have e : L (1, 0) = c := by
    have a : HasDerivAt (fun b : ℂ => (b, (0 : E))) (1, 0) 0 := (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const _ _)
    have := HasFDerivAt.comp_hasDerivAt (l := N) (f := fun b : ℂ => (b, (0 : E))) (x := (0 : ℂ)) (l' := L) (by exact H.hasFDerivAt) a
    exact this.unique hc
  have B := (H.isLittleO.def (c := ‖c‖ / 2) (by positivity))
  have t : Filter.Tendsto (fun q : (ℂ × ℂ) × E => (((q.1.1, q.2), (q.1.2, q.2)) : (ℂ × E) × (ℂ × E))) (𝓝 0) (𝓝 (0, 0)) := by
    have : Continuous fun q : (ℂ × ℂ) × E => (((q.1.1, q.2), (q.1.2, q.2)) : (ℂ × E) × (ℂ × E)) := by fun_prop
    exact this.tendsto 0
  filter_upwards [t.eventually B] with q hq he
  have m : ((q.1.1, q.2) : ℂ × E) - (q.1.2, q.2) = (q.1.1 - q.1.2) • (1, 0) := by ext <;> simp
  rw [he, sub_self, zero_sub, norm_neg, m, map_smul, e, norm_smul, norm_smul] at hq
  have n1 : ‖((1 : ℂ), (0 : E))‖ = 1 := by simp [Prod.norm_def]
  rw [n1, mul_one] at hq
  by_contra hne
  have p1 : 0 < ‖q.1.1 - q.1.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have p2 : 0 < ‖c‖ := norm_pos_iff.mpr c0
  nlinarith [mul_pos p1 p2]

theorem Ec_an {F F' : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (hF' : AnalyticAt ℂ F' 0) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b c : E → ℂ} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0) (hc : AnalyticAt ℂ c 0) (a0 : a 0 = 0) (b0 : b 0 = 0) (c0 : c 0 = 0) :
    AnalyticAt ℂ (fun x => Ec F F' (a x) (b x) (c x)) 0 := by
  have two : ∀ {u : E → ℂ}, AnalyticAt ℂ u 0 → AnalyticAt ℂ (fun x => u x / 2) 0 := fun h => h.div analyticAt_const two_ne_zero
  have m1 : AnalyticAt ℂ (fun x => (a x + b x) / 2) 0 := two (ha.add hb)
  have m2 : AnalyticAt ℂ (fun x => (b x + c x) / 2) 0 := two (hb.add hc)
  have d1 : AnalyticAt ℂ (fun x => (a x - b x) / 2) 0 := two (ha.sub hb)
  have d2 : AnalyticAt ℂ (fun x => (b x - c x) / 2) 0 := two (hb.sub hc)
  have z1 : (a 0 + b 0) / 2 = 0 := by rw [a0, b0]; simp
  have z2 : (b 0 + c 0) / 2 = 0 := by rw [b0, c0]; simp
  have co : ∀ z, AnalyticAt ℂ Complex.cos z := fun z => Complex.differentiable_cos.analyticAt z
  have si : ∀ z, AnalyticAt ℂ Complex.sin z := fun z => Complex.differentiable_sin.analyticAt z
  unfold Ec
  exact (two (((hF'.comp_of_eq m1 z1).mul ((co _).comp d1)).add ((hF.comp_of_eq m1 z1).mul ((si _).comp d1)))).add
    (two (((hF'.comp_of_eq m2 z2).mul ((co _).comp d2)).sub ((hF.comp_of_eq m2 z2).mul ((si _).comp d2))))
end Treschev
