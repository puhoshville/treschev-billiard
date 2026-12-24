import Treschev.Table.Equation

/-! # The reduced billiard map in the coordinates (ψ₀,ψ₁) of two consecutive bounce points

The complex map Σ(z,w) = ((χ⁻+χ)/2, (χ+χ⁺)/2) is a local biholomorphism. We put T = Σ∘ρ∘Σ⁻¹ and H = pr₁∘Σ⁻¹ on real points. Then T is real and
H∘T = λH. Since λ is not real, H is a local diffeomorphism ℝ² → ℂ. So no averaging is needed. -/
open Filter
open scoped Topology ENNReal
namespace Treschev

theorem lin2 {a b c d : ℂ} (h : a * d - b * c ≠ 0) : ∃ e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
    (e : ℂ × ℂ →L[ℂ] ℂ × ℂ) = (a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
      (c • ContinuousLinearMap.fst ℂ ℂ ℂ + d • ContinuousLinearMap.snd ℂ ℂ ℂ) ∧ ∀ y, (e.symm y).1 = (d * y.1 - b * y.2) / (a * d - b * c) := by
  refine ⟨ContinuousLinearEquiv.equivOfInverse ((a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
      (c • ContinuousLinearMap.fst ℂ ℂ ℂ + d • ContinuousLinearMap.snd ℂ ℂ ℂ))
    (((a * d - b * c)⁻¹ • (d • ContinuousLinearMap.fst ℂ ℂ ℂ - b • ContinuousLinearMap.snd ℂ ℂ ℂ)).prod
      ((a * d - b * c)⁻¹ • (a • ContinuousLinearMap.snd ℂ ℂ ℂ - c • ContinuousLinearMap.fst ℂ ℂ ℂ))) (fun x => ?_) (fun x => ?_), rfl, fun y => ?_⟩
  · ext <;> simp <;> rw [inv_mul_eq_iff_eq_mul₀ h] <;> ring
  · ext <;> simp
    · linear_combination x.1 * inv_mul_cancel₀ h
    · linear_combination x.2 * inv_mul_cancel₀ h
  · change (a * d - b * c)⁻¹ • (d * y.1 - b * y.2) = _
    rw [smul_eq_mul, div_eq_inv_mul]

/-- (z,w) ↦ (νz, ν⁻¹w) -/
noncomputable def mr (ν : ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ := (ν • ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ν⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ)
theorem mr_apply (ν : ℂ) (x : ℂ × ℂ) : mr ν x = (ν * x.1, ν⁻¹ * x.2) := rfl
theorem mr_norm {ν : ℂ} (h : ‖ν‖ = 1) (x : ℂ × ℂ) : ‖mr ν x‖ = ‖x‖ := by
  rw [mr_apply, Prod.norm_def, Prod.norm_def, norm_mul, norm_mul, norm_inv, h]; simp

/-- ℝ² → ℂ² -/
noncomputable def cx : ℝ × ℝ →L[ℝ] ℂ × ℂ := Complex.ofRealCLM.prodMap Complex.ofRealCLM
theorem cx_apply (p : ℝ × ℝ) : cx p = ((p.1 : ℂ), (p.2 : ℂ)) := rfl

theorem ev_at_zero {F : DS} (h : cf F (0, 0) = 0) : ev F 0 = 0 := by
  rw [ev]; refine (tsum_congr fun p => ?_).trans tsum_zero
  rcases p with ⟨a, b⟩
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · rw [ha, hb, h, zero_mul]
    · simp [hb]
  · simp [ha]

/-- the derivatives of the equation at the origin -/
theorem Ec_d1 {F F' : ℂ → ℂ} (F0 : F 0 = 1) (F'0 : F' 0 = 0) : HasDerivAt (fun b => Ec F F' (2 * 0 - b) b (2 * 0 - b)) (-1) 0 := by
  have e : (fun b => Ec F F' (2 * 0 - b) b (2 * 0 - b)) = fun b => -Complex.sin b := by
    funext b
    rw [Ec, show (2 * 0 - b + b) / 2 = 0 by ring, show (b + (2 * 0 - b)) / 2 = 0 by ring, F0, F'0,
      show (2 * 0 - b - b) / 2 = -b by ring, show (b - (2 * 0 - b)) / 2 = b by ring, Complex.sin_neg]; ring
  rw [e]
  have := (Complex.hasDerivAt_sin 0).neg
  rw [Complex.cos_zero] at this; exact this
theorem Ec_d2 {F F' : ℂ → ℂ} {c : ℂ} (hF : AnalyticAt ℂ F 0) (F0 : F 0 = 1) (F'0 : F' 0 = 0) (h : HasDerivAt F' c 0) :
    HasDerivAt (fun x => Ec F F' 0 0 x) ((1 + c) / 4) 0 := by
  have e : (fun x => Ec F F' 0 0 x) = fun x => (F' (x / 2) * Complex.cos (x / 2) + F (x / 2) * Complex.sin (x / 2)) / 2 := by
    funext x
    rw [Ec, show ((0 : ℂ) + 0) / 2 = 0 by ring, show ((0 : ℂ) - 0) / 2 = 0 by ring, F'0, Complex.sin_zero, zero_add, zero_sub, neg_div,
      Complex.cos_neg, Complex.sin_neg]; ring
  have d : HasDerivAt (fun x : ℂ => x / 2) (1 / 2) 0 := (hasDerivAt_id 0).div_const 2
  have z : (0 : ℂ) / 2 = 0 := by simp
  have h1 : HasDerivAt (fun x => F' (x / 2)) (c * (1 / 2)) 0 := HasDerivAt.comp (h₂ := F') 0 (by rw [z]; exact h) d
  have h2 : HasDerivAt (fun x => F (x / 2)) (deriv F 0 * (1 / 2)) 0 := HasDerivAt.comp (h₂ := F) 0 (by rw [z]; exact hF.differentiableAt.hasDerivAt) d
  rw [e]
  refine (((h1.mul d.ccos).add (h2.mul d.csin)).div_const 2).congr_deriv ?_
  simp [F0, F'0]; ring

theorem tends_real {α : Type*} {l : Filter α} {f : α → ℂ} (h : Tendsto f l (𝓝 0)) : Tendsto (fun a => (f a).re) l (𝓝 0) := by
  have := (Complex.continuous_re.tendsto 0).comp h
  rw [Complex.zero_re] at this; exact this

set_option maxHeartbeats 4000000 in
theorem local_conj {lam : ℂ} (hl : ‖lam‖ = 1) (him : lam.im ≠ 0) {f : PowerSeries ℂ} {φ : DS} (E : EL lam f φ = 0) (o : Ord 1 φ)
    (n10 : cf φ (1, 0) = 1) (n01 : cf φ (0, 1) = 1) (cφ : Cv φ) {r : ℝ} (hr : 0 < r) (hf : n1 r f ≠ ⊤) (fr : ∀ i, (PowerSeries.coeff i f).im = 0)
    (f0 : PowerSeries.coeff 0 f = 1) (f1 : PowerSeries.coeff 1 f = 0) {k : ℝ} (hk : 0 ≤ k) (f2 : 2 * PowerSeries.coeff 2 f = k) :
    ∃ (T : ℝ × ℝ → ℝ × ℝ) (H : ℝ × ℝ → ℂ) (a b c d : ℝ × ℝ → ℝ),
      AnalyticAt ℝ T 0 ∧ T 0 = 0 ∧ (∀ p, (T p).1 = p.2) ∧ AnalyticAt ℝ H 0 ∧ H 0 = 0 ∧
      (∃ M : (ℝ × ℝ) ≃L[ℝ] ℂ, HasStrictFDerivAt H (M : ℝ × ℝ →L[ℝ] ℂ) 0) ∧ (∀ᶠ p in 𝓝 0, H (T p) = lam * H p) ∧
      (Tendsto a (𝓝 0) (𝓝 0) ∧ Tendsto b (𝓝 0) (𝓝 0) ∧ Tendsto c (𝓝 0) (𝓝 0) ∧ Tendsto d (𝓝 0) (𝓝 0)) ∧
      ∀ᶠ p in 𝓝 0, p.1 = (a p + b p) / 2 ∧ p.2 = (b p + c p) / 2 ∧ (T p).2 = (c p + d p) / 2 ∧
        Ec (pe f) (pe (dd f)) (a p) (b p) (c p) = 0 ∧ Ec (pe f) (pe (dd f)) (b p) (c p) (d p) = 0 := by
  have l0 : lam ≠ 0 := norm_ne_zero_iff.mp (by rw [hl]; exact one_ne_zero)
  have hl' : ‖lam⁻¹‖ = 1 := by rw [norm_inv, hl, inv_one]
  have li := mul_inv_cancel₀ l0
  obtain ⟨ρ, ρ0, nφ, HE⟩ := EL_ev hl E o cφ hr hf
  -- the function χ and its shifts
  set χ : ℂ × ℂ → ℂ := ev φ with hχ
  have χa : AnalyticAt ℂ χ 0 := ev_an ρ0 nφ (by simpa using ρ0)
  have χ0 : χ 0 = 0 := ev_at_zero (o (0, 0) (by norm_num))
  have χd : HasStrictFDerivAt χ (ContinuousLinearMap.fst ℂ ℂ ℂ + ContinuousLinearMap.snd ℂ ℂ ℂ) 0 := by
    have := ev_lin ρ0 nφ; rw [n10, n01, one_smul, one_smul] at this; exact this
  have mz : ∀ ν : ℂ, mr ν 0 = 0 := fun ν => map_zero _
  set χm : ℂ × ℂ → ℂ := fun x => χ (mr lam⁻¹ x) with hχm
  set χp : ℂ × ℂ → ℂ := fun x => χ (mr lam x) with hχp
  set χq : ℂ × ℂ → ℂ := fun x => χ (mr lam (mr lam x)) with hχq
  have sa : ∀ ν : ℂ, AnalyticAt ℂ (fun x => χ (mr ν x)) 0 := fun ν => χa.comp_of_eq ((mr ν).analyticAt 0) (mz ν)
  have sd : ∀ ν : ℂ, HasStrictFDerivAt (fun x => χ (mr ν x)) ((ContinuousLinearMap.fst ℂ ℂ ℂ + ContinuousLinearMap.snd ℂ ℂ ℂ).comp (mr ν)) 0 := fun ν =>
    HasStrictFDerivAt.comp (g := χ) 0 (by rw [mz]; exact χd) (mr ν).hasStrictFDerivAt
  have qa : AnalyticAt ℂ χq 0 := (sa lam).comp_of_eq ((mr lam).analyticAt 0) (mz lam)
  have back : ∀ x, mr lam⁻¹ (mr lam x) = x := fun x => by
    rw [mr_apply, mr_apply, inv_inv]; ext <;> simp [l0]
  have E0 : ∀ x : ℂ × ℂ, ‖x‖ < ρ → Ec (pe f) (pe (dd f)) (χm x) (χ x) (χp x) = 0 := fun x hx => by
    have := HE x hx
    rw [hχm, hχp]; simp only [mr_apply, inv_inv]; exact this
  have E1 : ∀ x : ℂ × ℂ, ‖x‖ < ρ → Ec (pe f) (pe (dd f)) (χ x) (χp x) (χq x) = 0 := fun x hx => by
    have := E0 (mr lam x) (by rwa [mr_norm hl])
    simp only [hχm, back] at this; exact this
  -- the local biholomorphism Σ
  set Sg : ℂ × ℂ → ℂ × ℂ := fun x => ((χm x + χ x) / 2, (χ x + χp x) / 2) with hSg
  have Sa : AnalyticAt ℂ Sg 0 :=
    AnalyticAt.prod (((sa _).add χa).div analyticAt_const two_ne_zero) ((χa.add (sa _)).div analyticAt_const two_ne_zero)
  have S0 : Sg 0 = 0 := by simp only [hSg, hχm, hχp, mz, χ0]; simp
  have ne1 : 1 + lam ≠ 0 := fun h => him (by rw [show lam = -1 by linear_combination h]; simp)
  have dt : (lam⁻¹ + 1) / 2 * ((lam⁻¹ + 1) / 2) - (lam + 1) / 2 * ((1 + lam) / 2) ≠ 0 := fun h => by
    have h2 : (lam - 1) * (1 + lam) ^ 3 = 0 := by
      have : (1 + lam) ^ 2 * (1 - lam ^ 2) = 0 := by
        field_simp at h; linear_combination h
      linear_combination -this
    rcases mul_eq_zero.mp h2 with h | h
    · exact him (by rw [show lam = 1 by linear_combination h]; simp)
    · exact ne1 (pow_eq_zero_iff three_ne_zero |>.mp h)
  obtain ⟨e, he, hes⟩ := lin2 dt
  have Sd : HasStrictFDerivAt Sg (e : ℂ × ℂ →L[ℂ] ℂ × ℂ) 0 := by
    have h1 := ((sd lam⁻¹).add χd).mul_const (2⁻¹ : ℂ)
    have h2 := (χd.add (sd lam)).mul_const (2⁻¹ : ℂ)
    refine (h1.prodMk h2).congr_fderiv ?_
    rw [he]
    refine ContinuousLinearMap.ext fun x => ?_
    simp [mr_apply]; constructor <;> ring
  set P := Sd.toOpenPartialHomeomorph Sg with hP
  have Pc : (P : ℂ × ℂ → ℂ × ℂ) = Sg := Sd.toOpenPartialHomeomorph_coe
  have Ps : (0 : ℂ × ℂ) ∈ P.source := Sd.mem_toOpenPartialHomeomorph_source
  have Pt : (0 : ℂ × ℂ) ∈ P.target := by have := P.map_source Ps; rwa [Pc, S0] at this
  set Ψ : ℂ × ℂ → ℂ × ℂ := fun x => P.symm x with hΨ
  have Ψ0 : Ψ 0 = 0 := by have := P.left_inv Ps; rwa [Pc, S0] at this
  have Ψa : AnalyticAt ℂ Ψ 0 := by
    have := P.analyticAt_symm' (i := e) Ps (by rw [Pc]; exact Sa) (by rw [Pc]; exact Sd.hasFDerivAt.fderiv)
    rwa [Pc, S0] at this
  have Ψd : HasStrictFDerivAt Ψ (e.symm : ℂ × ℂ →L[ℂ] ℂ × ℂ) 0 := P.hasStrictFDerivAt_symm Pt (by
    rw [show P.symm 0 = 0 from Ψ0, Pc]; exact Sd)
  have LI : ∀ᶠ x in 𝓝 0, Ψ (Sg x) = x := by have := P.eventually_left_inverse Ps; rwa [Pc] at this
  have RI : ∀ᶠ x in 𝓝 0, Sg (Ψ x) = x := by have := P.eventually_right_inverse Pt; rwa [Pc] at this
  -- real points
  have cx0 : cx 0 = 0 := map_zero _
  set y : ℝ × ℝ → ℂ × ℂ := fun p => Ψ (cx p) with hy
  have ya : AnalyticAt ℝ y 0 := (Ψa.restrictScalars (𝕜 := ℝ)).comp_of_eq (cx.analyticAt 0) cx0
  have y0 : y 0 = 0 := by simp only [hy, cx0, Ψ0]
  have cxt : Tendsto cx (𝓝 0) (𝓝 0) := by have := cx.continuous.tendsto 0; rwa [cx0] at this
  have yt : Tendsto y (𝓝 0) (𝓝 0) := by have := ya.continuousAt.tendsto; rwa [y0] at this
  have an : ∀ {u : ℂ × ℂ → ℂ}, AnalyticAt ℂ u 0 → AnalyticAt ℝ (fun p => u (y p)) 0 := fun h =>
    (h.restrictScalars (𝕜 := ℝ)).comp_of_eq ya y0
  have tt : ∀ {u : ℂ × ℂ → ℂ}, AnalyticAt ℂ u 0 → u 0 = 0 → Tendsto (fun p => u (y p)) (𝓝 0) (𝓝 0) := fun h h0 => by
    have := (an h).continuousAt.tendsto; simp only [y0, h0] at this; exact this
  have cj0 : ∀ {u : ℝ × ℝ → ℂ}, Tendsto u (𝓝 0) (𝓝 0) → Tendsto (fun p => starRingEnd ℂ (u p)) (𝓝 0) (𝓝 0) := fun h => by
    have := (Complex.continuous_conj.tendsto 0).comp h; rw [map_zero] at this; exact this
  have z1 : χm 0 = 0 := by simp only [hχm, mz, χ0]
  have z2 : χp 0 = 0 := by simp only [hχp, mz, χ0]
  have z3 : χq 0 = 0 := by simp only [hχq, mz, χ0]
  have t0 := tt χa χ0
  have t1 := tt (sa lam⁻¹) z1
  have t2 := tt (sa lam) z2
  have t3 := tt qa z3
  -- local uniqueness
  set s := r / 2 with hs
  have s0 : 0 < s := by positivity
  have hf1 : n1 s (dd f) ≠ ⊤ := n1_dd_ne s0 (by linarith) hf
  have Fa : AnalyticAt ℂ (pe f) 0 := pe_an hr hf (by simpa using hr)
  have Fa' : AnalyticAt ℂ (pe (dd f)) 0 := pe_an s0 hf1 (by simpa using s0)
  have F0 : pe f 0 = 1 := by rw [pe_zero, f0]
  have F0' : pe (dd f) 0 = 0 := by rw [pe_zero, coeff_dd, f1, zero_mul]
  have F0'' : HasDerivAt (pe (dd f)) k 0 := by
    have := pe_deriv hf1 (x := 0) (by simpa using s0)
    rw [pe_zero, coeff0_dd2, f2] at this; exact this
  have cF := pe_conj fr
  have cF' := pe_conj (dd_real fr)
  have a1 : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.1) 0 := analyticAt_fst
  have a2 : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.2.1) 0 := analyticAt_fst.comp analyticAt_snd
  have a3 : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.2.2) 0 := analyticAt_snd.comp analyticAt_snd
  have I1 := inj_first (N := fun q : ℂ × ℂ × ℂ => Ec (pe f) (pe (dd f)) (2 * q.2.1 - q.1) q.1 (2 * q.2.2 - q.1))
    (Ec_an Fa Fa' ((analyticAt_const.mul a2).sub a1) a1 ((analyticAt_const.mul a3).sub a1) (by simp) rfl (by simp)) (c := -1) (by norm_num) (Ec_d1 F0 F0')
  have k4 : (1 + (k : ℂ)) / 4 ≠ 0 := by
    have : ((1 + k) / 4 : ℝ) ≠ 0 := by positivity
    have := Complex.ofReal_ne_zero.mpr this; push_cast at this; exact this
  have I2 := inj_first (N := fun q : ℂ × ℂ × ℂ => Ec (pe f) (pe (dd f)) q.2.1 q.2.2 q.1)
    (Ec_an Fa Fa' a2 a3 a1 rfl rfl rfl) k4 (Ec_d2 Fa F0 F0' F0'')
  have T1 : Tendsto (fun p : ℝ × ℝ => (((χ (y p), starRingEnd ℂ (χ (y p))), cx p) : (ℂ × ℂ) × ℂ × ℂ)) (𝓝 0) (𝓝 0) :=
    (t0.prodMk_nhds (cj0 t0)).prodMk_nhds cxt
  have T2 : Tendsto (fun p : ℝ × ℝ => (((χq (y p), starRingEnd ℂ (χq (y p))), (χ (y p), χp (y p))) : (ℂ × ℂ) × ℂ × ℂ)) (𝓝 0) (𝓝 0) :=
    (t3.prodMk_nhds (cj0 t3)).prodMk_nhds (t0.prodMk_nhds t2)
  have sm : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ‖y p‖ < ρ := yt.eventually (by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ) ρ0] with x hx using by simpa using hx)
  have main : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), Sg (y p) = cx p ∧ ‖y p‖ < ρ ∧ (((χm (y p)).re : ℝ) : ℂ) = χm (y p) ∧ (((χ (y p)).re : ℝ) : ℂ) = χ (y p) ∧
      (((χp (y p)).re : ℝ) : ℂ) = χp (y p) ∧ (((χq (y p)).re : ℝ) : ℂ) = χq (y p) := by
    filter_upwards [cxt.eventually RI, sm, T1.eventually I1, T2.eventually I2] with p h1 h2 h3 h4
    change Sg (y p) = cx p at h1
    have e1 : χm (y p) = 2 * (p.1 : ℂ) - χ (y p) := by
      have := congrArg Prod.fst h1; change (χm (y p) + χ (y p)) / 2 = (p.1 : ℂ) at this; linear_combination 2 * this
    have e2 : χp (y p) = 2 * (p.2 : ℂ) - χ (y p) := by
      have := congrArg Prod.snd h1; change (χ (y p) + χp (y p)) / 2 = (p.2 : ℂ) at this; linear_combination 2 * this
    have q0 := E0 _ h2
    have q1 := E1 _ h2
    have ct : starRingEnd ℂ 2 = 2 := map_ofNat _ 2
    have r0 : χ (y p) = starRingEnd ℂ (χ (y p)) := h3 (by
      simp only [cx_apply]
      rw [← e1, ← e2, q0]
      have := Ec_conj cF cF' (χm (y p)) (χ (y p)) (χp (y p))
      rw [q0, map_zero, e1, e2, map_sub, map_sub, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ct] at this
      exact this.symm)
    have c0 : (((χ (y p)).re : ℝ) : ℂ) = χ (y p) := Complex.conj_eq_iff_re.mp r0.symm
    have rp : starRingEnd ℂ (χp (y p)) = χp (y p) := by
      rw [e2, map_sub, map_mul, ct, Complex.conj_ofReal, ← r0]
    have rm : starRingEnd ℂ (χm (y p)) = χm (y p) := by
      rw [e1, map_sub, map_mul, ct, Complex.conj_ofReal, ← r0]
    have rq : χq (y p) = starRingEnd ℂ (χq (y p)) := h4 (by
      rw [q1]
      have := Ec_conj cF cF' (χ (y p)) (χp (y p)) (χq (y p))
      rw [q1, map_zero, ← r0, rp] at this
      exact this.symm)
    exact ⟨h1, h2, Complex.conj_eq_iff_re.mp rm, c0, Complex.conj_eq_iff_re.mp rp, Complex.conj_eq_iff_re.mp rq.symm⟩
  have rean : ∀ {u : ℝ × ℝ → ℂ}, AnalyticAt ℝ u 0 → AnalyticAt ℝ (fun p => (u p).re) 0 := fun h => (Complex.reCLM.analyticAt _).comp h
  refine ⟨fun p => (p.2, ((χp (y p)).re + (χq (y p)).re) / 2), fun p => (y p).1, fun p => (χm (y p)).re, fun p => (χ (y p)).re, fun p => (χp (y p)).re,
    fun p => (χq (y p)).re, analyticAt_snd.prod (((rean (an (sa lam))).add (rean (an qa))).div analyticAt_const two_ne_zero), ?_, fun _ => rfl,
    analyticAt_fst.comp ya, by simp only [y0]; rfl, ?_, ?_, ⟨tends_real t1, tends_real t0, tends_real t2, tends_real t3⟩, ?_⟩
  · simp only [y0, z2, z3]; simp
  · set M0 : ℝ × ℝ →L[ℝ] ℂ := ((ContinuousLinearMap.fst ℂ ℂ ℂ).restrictScalars ℝ).comp (((e.symm : ℂ × ℂ →L[ℂ] ℂ × ℂ).restrictScalars ℝ).comp cx) with hM0
    have Mv : ∀ p : ℝ × ℝ, M0 p = ((lam⁻¹ + 1) / 2 * p.1 - (lam + 1) / 2 * p.2) / ((lam⁻¹ + 1) / 2 * ((lam⁻¹ + 1) / 2) - (lam + 1) / 2 * ((1 + lam) / 2)) :=
      fun p => hes (cx p)
    have inj : Function.Injective M0 := (injective_iff_map_eq_zero M0).mpr fun p hp => by
      rw [Mv, div_eq_zero_iff] at hp
      have h := hp.resolve_right dt
      have h2 : (1 + lam) * ((p.1 : ℂ) - lam * p.2) = 0 := by
        linear_combination 2 * lam * h - (p.1 : ℂ) * li
      have h3 := (mul_eq_zero.mp h2).resolve_left ne1
      have i := congrArg Complex.im h3
      have r := congrArg Complex.re h3
      simp at i r
      have p2 : p.2 = 0 := i.resolve_left him
      rw [p2] at r
      exact Prod.ext (by simpa using r) p2
    have fin : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
    refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq (M0 : ℝ × ℝ →ₗ[ℝ] ℂ) inj fin).toContinuousLinearEquiv, ?_⟩
    have D : HasStrictFDerivAt (fun p => (y p).1) M0 0 := by
      have d1 : HasStrictFDerivAt y (((e.symm : ℂ × ℂ →L[ℂ] ℂ × ℂ).restrictScalars ℝ).comp cx) 0 :=
        HasStrictFDerivAt.comp (g := Ψ) 0 (by rw [cx0]; exact Ψd.restrictScalars ℝ) cx.hasStrictFDerivAt
      exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).restrictScalars ℝ).hasStrictFDerivAt.comp 0 d1
    exact D.congr_fderiv (ContinuousLinearMap.ext fun p => rfl)
  · have mt : Tendsto (fun p => mr lam (y p)) (𝓝 0) (𝓝 0) := by
      have := ((mr lam).continuous.tendsto 0).comp yt; rw [mz] at this; exact this
    filter_upwards [main, mt.eventually LI] with p ⟨h1, _, _, _, h5, h6⟩ h7
    have e2 : (χ (y p) + χp (y p)) / 2 = (p.2 : ℂ) := by
      have := congrArg Prod.snd h1; exact this
    have : cx (p.2, ((χp (y p)).re + (χq (y p)).re) / 2) = Sg (mr lam (y p)) := by
      rw [cx_apply]; push_cast; rw [h5, h6, ← e2]
      simp only [hSg, hχm, back]; rfl
    change (Ψ (cx (p.2, ((χp (y p)).re + (χq (y p)).re) / 2))).1 = _
    rw [this, h7]; rfl
  · filter_upwards [main] with p ⟨h1, h2, h3, h4, h5, h6⟩
    have e1 := congrArg Prod.fst h1
    have e2 := congrArg Prod.snd h1
    change (χm (y p) + χ (y p)) / 2 = (p.1 : ℂ) at e1
    change (χ (y p) + χp (y p)) / 2 = (p.2 : ℂ) at e2
    refine ⟨?_, ?_, rfl, by rw [h3, h4, h5]; exact E0 _ h2, by rw [h4, h5, h6]; exact E1 _ h2⟩
    · rw [← h3, ← h4] at e1; exact_mod_cast e1.symm
    · rw [← h4, ← h5] at e2; exact_mod_cast e2.symm
end Treschev
