import Treschev.Table.Local
import Treschev.Table.Coeff
import Treschev.Table.Glue
import Treschev.Table.Ellipse
set_option linter.deprecated false

/-! # Theorem 1.3: a billiard table that is locally conjugate to a rotation and is not an ellipse

The plane is ℂ. The billiard is described by `Bounce Ω a x b`: a, x, b are consecutive bounce points of a trajectory in Ω. -/
open Set Filter
open scoped Topology ENNReal ContDiff
namespace Treschev

/-- the real function given by a series with real coefficients -/
noncomputable def fR (f : PowerSeries ℂ) (x : ℝ) : ℝ := (pe f x).re

section real
variable {f : PowerSeries ℂ} (fr : ∀ i, (PowerSeries.coeff i f).im = 0)
include fr
theorem fR_eq (x : ℝ) : ((fR f x : ℝ) : ℂ) = pe f x := Complex.conj_eq_iff_re.mp (by rw [← pe_conj fr, Complex.conj_ofReal])
end real
theorem fR_an {f : PowerSeries ℂ} {r : ℝ} (hr : 0 < r) (hf : n1 r f ≠ ⊤) {x : ℝ} (hx : |x| < r) : AnalyticAt ℝ (fR f) x := by
  have h : AnalyticAt ℂ (pe f) ((x : ℝ) : ℂ) := pe_an hr hf (by simpa using hx)
  exact (Complex.reCLM.analyticAt _).comp ((h.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x))
theorem fR_deriv {f : PowerSeries ℂ} {r : ℝ} (hf : n1 r f ≠ ⊤) {x : ℝ} (hx : |x| < r) : HasDerivAt (fR f) (fR (dd f) x) x :=
  (pe_deriv hf (x := x) (by simpa using hx)).real_of_complex
theorem ball_abs {r : ℝ} (hr : 0 < r) : ∀ᶠ x in 𝓝 (0 : ℝ), |x| < r := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with x hx using by simpa using hx

/-- the table of the series f -/
theorem exists_table {f : PowerSeries ℂ} (fr : ∀ i, (PowerSeries.coeff i f).im = 0) (fe : ∀ i, Odd i → PowerSeries.coeff i f = 0)
    (f0 : PowerSeries.coeff 0 f = 1) {k : ℝ} (hk : 0 ≤ k) (f2 : 2 * PowerSeries.coeff 2 f = k) {r : ℝ} (hr : 0 < r) (hf : n1 r f ≠ ⊤) :
    ∃ g, Supp g ∧ (∀ᶠ x in 𝓝 0, ((g x : ℝ) : ℂ) = pe f x) ∧ (∀ᶠ x in 𝓝 0, ((deriv g x : ℝ) : ℂ) = pe (dd f) x) ∧ AnalyticAt ℝ g 0 := by
  have s0 : 0 < r / 2 := by positivity
  have hf1 : n1 (r / 2) (dd f) ≠ ⊤ := n1_dd_ne s0 (by linarith) hf
  have z : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hr
  have d1 : deriv (fR f) =ᶠ[𝓝 0] fR (dd f) := by filter_upwards [ball_abs hr] with x hx using (fR_deriv hf hx).deriv
  obtain ⟨g, hg, e⟩ := exists_support (f := fR f) (k := k) hr
    (fun x hx => ((fR_an hr hf (by simpa using hx)).contDiffAt).contDiffWithinAt)
    (fun x => by
      rw [fR, fR, pe, pe]; congr 1
      refine tsum_congr fun i => ?_
      rcases Nat.even_or_odd i with h | h
      · push_cast; rw [h.neg_pow]
      · rw [fe i h, zero_mul, zero_mul])
    (by rw [fR, Complex.ofReal_zero, pe_zero, f0, Complex.one_re]) hk
    (by rw [d1.deriv_eq, (fR_deriv hf1 (x := 0) (by simpa using s0)).deriv, fR, Complex.ofReal_zero, pe_zero, coeff0_dd2, f2, Complex.ofReal_re])
  refine ⟨g, hg, ?_, ?_, (fR_an hr hf (by simpa using hr)).congr e.symm⟩
  · filter_upwards [e] with x hx; rw [hx, fR_eq fr]
  · filter_upwards [e.deriv, d1] with x h1 h2; rw [h1, h2, fR_eq (dd_real fr)]

theorem bd_an {g : ℝ → ℝ} (h : AnalyticAt ℝ g 0) : AnalyticAt ℝ (bd g) 0 := by
  have o : ∀ {u : ℝ → ℝ}, AnalyticAt ℝ u 0 → AnalyticAt ℝ (fun x => (u x : ℂ)) 0 := fun h => (Complex.ofRealCLM.analyticAt _).comp h
  have e : AnalyticAt ℝ u 0 := by
    have : AnalyticAt ℂ (fun z : ℂ => Complex.exp (z * Complex.I)) ((0 : ℝ) : ℂ) := (analyticAt_id.mul analyticAt_const).cexp'
    exact (this.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt 0)
  exact ((o h).add ((o h.deriv).mul analyticAt_const)).mul e

/-- **No conic**: f₂ > 0 and f₄ > 0 are incompatible with f² = 1 + e sin². -/
theorem no_sq {f : PowerSeries ℂ} (fr : ∀ i, (PowerSeries.coeff i f).im = 0) {r : ℝ} (hr : 0 < r) (hf : n1 r f ≠ ⊤)
    (f0 : PowerSeries.coeff 0 f = 1) (f1 : PowerSeries.coeff 1 f = 0) (f3 : PowerSeries.coeff 3 f = 0) {p q : ℝ} (p0 : 0 < p) (q0 : 0 < q)
    (f2 : PowerSeries.coeff 2 f = p) (f4 : PowerSeries.coeff 4 f = q) (e : ℝ) :
    ¬ ∀ᶠ x : ℝ in 𝓝 0, pe f x ^ 2 = 1 + e * Complex.sin x ^ 2 := fun h => by
  set P : PowerSeries ℂ := f * f - (1 + PowerSeries.C (e : ℂ) * (sinc * sinc)) with hP
  have eK : ∀ c : ℂ, emb (PowerSeries.C c) = K c := fun c => ext_cf fun p => by
    rw [cf_emb, cf_K, PowerSeries.coeff_C]
    rcases p with ⟨a, b⟩
    by_cases h : a = 0 <;> by_cases h' : b = 0 <;> simp [h, h']
  have eP : emb P = emb f * emb f - (K 1 + K e * (emb sinc * emb sinc)) := by
    rw [hP, map_sub, map_mul, map_add, map_mul, map_mul, map_one, eK, K_one]
  have nf : nm r (emb f) ≠ ⊤ := by rwa [← n1_emb]
  have ns : nm r (emb sinc) ≠ ⊤ := by rw [← n1_emb]; exact n1_sin hr.le
  have a1 := nm_mul_ne nf nf
  have a2 := nm_mul_ne ns ns
  have a3 := nm_mul_ne (nm_K_ne (r := r) (e : ℂ)) a2
  have a4 := nm_add_ne (nm_K_ne (r := r) 1) a3
  have P0 : P = 0 := by
    refine pe_inj hr (by rw [n1_emb, eP]; exact nm_sub_ne a1 a4) ?_
    filter_upwards [h, ball_abs hr] with x hx hxr
    have nx : ‖((x : ℂ), (0 : ℂ))‖ ≤ r := by rw [Prod.norm_def]; exact max_le (by simpa using hxr.le) (by simpa using hr.le)
    rw [pe_emb, eP, ev_sub a1 a4 nx, ev_mul hr nf nf nx, ev_add (nm_K_ne _) a3 nx, ev_K, ev_K_mul, ev_mul hr ns ns nx, ← pe_emb, ← pe_emb, pe_sin]
    linear_combination hx
  have s0 : PowerSeries.coeff 0 sinc = 0 := by rw [coeff_sinc]; simp
  have s1 : PowerSeries.coeff 1 sinc = 1 := by rw [coeff_sinc]; simp [← two_mul]
  have s2 : PowerSeries.coeff 2 sinc = 0 := by rw [coeff_sinc]; simp
  have s3 : PowerSeries.coeff 3 sinc = -1 / 6 := by
    rw [coeff_sinc, show (-Complex.I) ^ 3 = -Complex.I ^ 3 by ring, Complex.I_pow_three]
    have := Complex.I_ne_zero
    simp [Nat.factorial]; field_simp; norm_num
  have c2 := congrArg (PowerSeries.coeff 2) P0
  have c4 := congrArg (PowerSeries.coeff 4) P0
  have an2 : ∀ a b : PowerSeries ℂ, PowerSeries.coeff 2 (a * b) = PowerSeries.coeff 0 a * PowerSeries.coeff 2 b + PowerSeries.coeff 1 a * PowerSeries.coeff 1 b +
      PowerSeries.coeff 2 a * PowerSeries.coeff 0 b := fun a b => by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp [Finset.sum_range_succ]
  have an4 : ∀ a b : PowerSeries ℂ, PowerSeries.coeff 4 (a * b) = PowerSeries.coeff 0 a * PowerSeries.coeff 4 b + PowerSeries.coeff 1 a * PowerSeries.coeff 3 b +
      PowerSeries.coeff 2 a * PowerSeries.coeff 2 b + PowerSeries.coeff 3 a * PowerSeries.coeff 1 b + PowerSeries.coeff 4 a * PowerSeries.coeff 0 b := fun a b => by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp [Finset.sum_range_succ]
  rw [hP, map_sub, map_add, PowerSeries.coeff_C_mul, an2, an2, PowerSeries.coeff_one, map_zero, f0, f1, f2, s0, s1] at c2
  rw [hP, map_sub, map_add, PowerSeries.coeff_C_mul, an4, an4, PowerSeries.coeff_one, map_zero, f0, f1, f2, f3, f4, s0, s1, s2, s3] at c4
  norm_num at c2 c4
  have r2 : p + p - e = 0 := by exact_mod_cast (by linear_combination c2 : (p : ℂ) + p - e = 0)
  have r4 : 2 * q + p * p + e / 3 = 0 := by
    have : (2 * q + p * p + e / 3 : ℂ) = 0 := by linear_combination c4
    exact_mod_cast this
  nlinarith [mul_pos p0 p0]

/-- the equation gives a bounce -/
theorem bounce_of {g : ℝ → ℝ} (hg : Supp g) (g0 : g 0 = 1) {F F' : ℂ → ℂ} (e0 : ∀ᶠ x in 𝓝 0, ((g x : ℝ) : ℂ) = F x)
    (e1 : ∀ᶠ x in 𝓝 0, ((deriv g x : ℝ) : ℂ) = F' x) {T : ℝ × ℝ → ℝ × ℝ} {a b c d : ℝ × ℝ → ℝ}
    (ta : Tendsto a (𝓝 0) (𝓝 0)) (tb : Tendsto b (𝓝 0) (𝓝 0)) (tc : Tendsto c (𝓝 0) (𝓝 0)) (td : Tendsto d (𝓝 0) (𝓝 0))
    (h : ∀ᶠ p in 𝓝 0, p.1 = (a p + b p) / 2 ∧ p.2 = (b p + c p) / 2 ∧ (T p).2 = (c p + d p) / 2 ∧ Ec F F' (a p) (b p) (c p) = 0 ∧ Ec F F' (b p) (c p) (d p) = 0) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), Bounce (body g) (bd g p.1) (-bd g p.2) (bd g (T p).2) := by
  have dg0 : deriv g 0 = 0 := by have := hg.deven 0; rw [neg_zero] at this; linarith
  have b0 : bd g 0 = 1 := by rw [bd, g0, dg0]; simp [u]
  have cre : Continuous fun ψ => (bd g ψ).re := Complex.continuous_re.comp hg.bd_smooth.continuous
  have pre : ∀ᶠ ψ in 𝓝 (0 : ℝ), 0 < (bd g ψ).re := cre.continuousAt.eventually (lt_mem_nhds (show 0 < (bd g 0).re by rw [b0]; simp))
  have half : ∀ {u v : ℝ × ℝ → ℝ}, Tendsto u (𝓝 0) (𝓝 0) → Tendsto v (𝓝 0) (𝓝 0) → Tendsto (fun p => (u p + v p) / 2) (𝓝 0) (𝓝 0) := fun hu hv => by
    simpa using (hu.add hv).div_const 2
  have q : ∀ᶠ x in 𝓝 (0 : ℝ), |x| < Real.pi / 2 := ball_abs (by positivity)
  have G := e0.and (e1.and pre)
  have key : ∀ a b c : ℝ, (∀ x ∈ ({(a + b) / 2, (b + c) / 2} : Set ℝ), ((g x : ℝ) : ℂ) = F x ∧ ((deriv g x : ℝ) : ℂ) = F' x ∧ 0 < (bd g x).re) → |b| < Real.pi / 2 →
      Ec F F' a b c = 0 → (bd g ((a + b) / 2) + bd g ((b + c) / 2)).arg = b := fun a b c hx hb hE => by
    obtain ⟨x1, x2, x3⟩ := hx _ (Or.inl rfl)
    obtain ⟨y1, y2, y3⟩ := hx _ (Or.inr rfl)
    refine (arg_iff (arc_ne x3 y3) hb).mpr ?_
    rw [hg.chord_S, (hg.S_deriv2 a b).deriv, (hg.S_deriv1 b c).deriv]
    rw [Ec] at hE
    push_cast at x1 x2 y1 y2
    rw [← x1, ← x2, ← y1, ← y2] at hE
    have : (((deriv g ((a + b) / 2) * Real.cos ((a - b) / 2) + g ((a + b) / 2) * Real.sin ((a - b) / 2)) / 2 +
      (deriv g ((b + c) / 2) * Real.cos ((b - c) / 2) - g ((b + c) / 2) * Real.sin ((b - c) / 2)) / 2 : ℝ) : ℂ) = 0 := by push_cast; exact hE
    rw [Complex.ofReal_eq_zero.mp this, mul_zero]
  have q2 : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), |p.2| < Real.pi / 2 := (continuous_snd.tendsto' (0 : ℝ × ℝ) 0 rfl).eventually q
  filter_upwards [h, (half ta tb).eventually G, (half tb tc).eventually G, (half tc td).eventually G, tb.eventually q, tc.eventually q, q2]
    with p ⟨h1, h2, h3, h4, h5⟩ g1 g2 g3 qb qc qp
  have k1 := key (a p) (b p) (c p) (by rintro x (rfl | rfl); exacts [g1, g2]) qb h4
  have k2 := key (b p) (c p) (d p) (by rintro x (rfl | rfl); exacts [g2, g3]) qc h5
  rw [← h1, ← h2] at k1
  rw [← h2, ← h3] at k2
  refine (hg.bounce_iff (by rw [h1]; exact g1.2.2) (by rw [h2]; exact g2.2.2) (by rw [h3]; exact g3.2.2) qp).mpr ?_
  rw [k1, k2, h2]; ring

/-- **Theorem 1.3.** Let λ = e^{iθ} be Diophantine. There is a compact strictly convex table Ω, symmetric in both coordinate axes, with a regular C^∞
boundary curve γ, real-analytic near the bounce points ±1 of the horizontal two-periodic orbit, such that
(a) in the coordinates (s,t) ↦ (γ(s), -γ(t)) of two consecutive bounce points the billiard map followed by the central symmetry is a real-analytic map T,
    and a real-analytic local diffeomorphism H : ℝ² → ℂ conjugates T with the rotation by θ;
(a') the second iterate of the billiard map is conjugate by H to the rotation by 2θ near both points of the orbit;
(b) no ellipse contains the arcs near both bounce points. -/
theorem billiard (θ γ₀ τ : ℝ) (hγ : 0 < γ₀)
    (hd : ∀ s : ℤ, s ≠ 0 → γ₀ * |(s : ℝ)| ^ (-τ) ≤ ‖Complex.exp (θ * Complex.I) ^ s - 1‖) :
    ∃ (Ω : Set ℂ) (γ : ℝ → ℂ),
      (IsCompact Ω ∧ StrictConvex ℝ Ω ∧ (interior Ω).Nonempty ∧ ∀ x ∈ Ω, -x ∈ Ω ∧ starRingEnd ℂ x ∈ Ω) ∧
      (ContDiff ℝ ∞ γ ∧ (∀ s, deriv γ s ≠ 0) ∧ Function.Periodic γ (2 * Real.pi) ∧ InjOn γ (Ico 0 (2 * Real.pi)) ∧ frontier Ω = range γ) ∧
      (γ 0 = 1 ∧ Function.Antiperiodic γ Real.pi ∧ AnalyticAt ℝ γ 0 ∧ AnalyticAt ℝ γ Real.pi) ∧
      (Bounce Ω 1 (-1) 1 ∧ Bounce Ω (-1) 1 (-1)) ∧
      (∃ (T : ℝ × ℝ → ℝ × ℝ) (H : ℝ × ℝ → ℂ), AnalyticAt ℝ T 0 ∧ T 0 = 0 ∧ AnalyticAt ℝ H 0 ∧ H 0 = 0 ∧
        (∃ M : (ℝ × ℝ) ≃L[ℝ] ℂ, HasStrictFDerivAt H (M : ℝ × ℝ →L[ℝ] ℂ) 0) ∧
        (∀ᶠ p in 𝓝 0, (T p).1 = p.2 ∧ ∀ b, Bounce Ω (γ p.1) (-γ p.2) b ↔ b = γ (T p).2) ∧
        (∀ᶠ p in 𝓝 0, H (T p) = Complex.exp (θ * Complex.I) * H p) ∧
        (∀ᶠ p in 𝓝 0, ∀ b c, (Bounce Ω (γ p.1) (-γ p.2) b ∧ Bounce Ω (-γ p.2) b c) ↔ (b = γ (T (T p)).1 ∧ c = -γ (T (T p)).2)) ∧
        (∀ᶠ p in 𝓝 0, ∀ b c, (Bounce Ω (-γ p.1) (γ p.2) b ∧ Bounce Ω (γ p.2) b c) ↔ (b = -γ (T (T p)).1 ∧ c = γ (T (T p)).2)) ∧
        (∀ᶠ p in 𝓝 0, H (T (T p)) = Complex.exp ((2 * θ : ℝ) * Complex.I) * H p)) ∧
      ¬ ∃ A : ℂ ≃ᵃ[ℝ] ℂ, ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ A '' Metric.sphere 0 1 ∧ -γ s ∈ A '' Metric.sphere 0 1 := by
  obtain ⟨f, fr, ⟨r, hr, sf⟩, ⟨φ, F, -, odd, ⟨r', hr', sφ⟩⟩, -⟩ := treschev θ γ₀ τ hγ hd
  have hf : n1 r f ≠ ⊤ := n1_of_summable hr.le sf
  have cφ : Cv φ := ⟨r', hr', nm_of_summable hr'.le sφ⟩
  set lam := Complex.exp (θ * Complex.I) with hlam
  have hl : ‖lam‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hD : Dio lam γ₀ τ := hd
  -- λ is not real
  have him : lam.im ≠ 0 := fun h => by
    have hre : lam.re ^ 2 = 1 := by
      have := Complex.sq_norm lam; rw [hl, Complex.normSq_apply, h] at this; linarith
    refine dio_ne hγ hD 2 (by norm_num) ?_
    have : lam = lam.re := Complex.ext rfl (by simpa using h)
    rw [this]; exact_mod_cast hre
  have hs : Real.sin θ ≠ 0 := by rw [hlam, Complex.exp_ofReal_mul_I_im] at him; exact him
  have half : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
  have hc : Real.cos (θ / 2) ≠ 0 := fun h => hs (by rw [half, h, mul_zero])
  have hsn : Real.sin (θ / 2) ≠ 0 := fun h => hs (by rw [half, h]; ring)
  have ht : Real.tan (θ / 2) ≠ 0 := by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hsn hc
  obtain ⟨f2, f4⟩ := f_coeff hc F odd
  have k0 : 0 < Real.tan (θ / 2) ^ 2 := by positivity
  have f2' : 2 * PowerSeries.coeff 2 f = ((Real.tan (θ / 2) ^ 2 : ℝ) : ℂ) := by rw [f2]; push_cast; ring
  have f1 := F.even 1 (by decide)
  have f3 := F.even 3 (by decide)
  have oφ : Ord 1 φ := fun p hp => by
    rw [show p = (0, 0) from Prod.ext (by simp only; omega) (by simp only; omega)]; exact F.z0
  obtain ⟨g, hg, e0, e1, ga⟩ := exists_table fr F.even F.f0 k0.le f2' hr hf
  have g0 : g 0 = 1 := by
    have := e0.self_of_nhds; rw [Complex.ofReal_zero, pe_zero, F.f0] at this; exact_mod_cast this
  have dg0 : deriv g 0 = 0 := by have := hg.deven 0; rw [neg_zero] at this; linarith
  have b0 : bd g 0 = 1 := by rw [bd, g0, dg0]; simp [u]
  obtain ⟨T, H, a, b, c, d, Ta, T0, T1, Ha, H0, HM, HT, ⟨ta, tb, tc, td⟩, hp⟩ :=
    local_conj hl him F.eq oφ F.z1 F.z2 cφ hr hf fr F.f0 f1 k0.le f2'
  have B := bounce_of hg g0 e0 e1 ta tb tc td hp
  have hN : ∀ x ∈ body g, -x ∈ body g := fun x hx => hg.neg_mem hx
  have Bi : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ b, Bounce (body g) (bd g p.1) (-bd g p.2) b ↔ b = bd g (T p).2 := by
    filter_upwards [B] with p h b
    exact ⟨fun h' => hg.next_unique h' h, fun e => e ▸ h⟩
  have Bn : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ b, Bounce (body g) (-bd g p.1) (bd g p.2) b ↔ b = -bd g (T p).2 := by
    filter_upwards [Bi] with p h b
    rw [← neg_eq_iff_eq_neg, ← h]
    exact ⟨fun h' => by simpa using h'.neg hN, fun h' => by simpa using h'.neg hN⟩
  have Tt : Tendsto T (𝓝 0) (𝓝 0) := by have := Ta.continuousAt.tendsto; rwa [T0] at this
  have B0 : Bounce (body g) 1 (-1) 1 := by
    have := B.self_of_nhds; rw [T0] at this; simpa [b0] using this
  refine ⟨body g, bd g, ⟨hg.compact, hg.strict, ⟨0, hg.zero_mem⟩, fun x hx => ⟨hg.neg_mem hx, hg.conj_mem hx⟩⟩,
    ⟨hg.bd_smooth, hg.bd_deriv_ne, hg.bd_two_pi, hg.injOn, hg.frontier_eq⟩, ⟨b0, hg.bd_pi, bd_an ga, ?_⟩, ⟨B0, by simpa using B0.neg hN⟩,
    ⟨T, H, Ta, T0, Ha, H0, HM, Bi.mono fun p h => ⟨T1 p, h⟩, HT, ?_, ?_, ?_⟩, ?_⟩
  · have e : bd g = fun s => -bd g (s - Real.pi) := funext fun s => by rw [← hg.bd_pi, sub_add_cancel]
    rw [e]
    exact ((bd_an ga).comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp)).neg
  · filter_upwards [Bi, Tt.eventually Bn] with p h1 h2 b c
    have := T1 p; have t := T1 (T p)
    rw [h1, t]
    refine and_congr_right fun e => ?_
    rw [e, ← this]; exact h2 c
  · filter_upwards [Bn, Tt.eventually Bi] with p h1 h2 b c
    have := T1 p; have t := T1 (T p)
    rw [h1, t]
    refine and_congr_right fun e => ?_
    rw [e, ← this]; exact h2 c
  · filter_upwards [HT, Tt.eventually HT] with p h1 h2
    rw [h2, h1, ← mul_assoc, hlam, ← Complex.exp_add]; congr 2; push_cast; ring
  · rintro ⟨A, hA⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, ne, hq⟩ := ellipse_quad A
    obtain ⟨e, he⟩ := hg.conic g0 (hA.mono fun s h => ⟨hq _ h.1, hq _ h.2⟩) ne
    refine no_sq fr hr hf F.f0 f1 f3 (p := Real.tan (θ / 2) ^ 2 / 2) (q := Real.tan (θ / 2) ^ 4 / 24) (by positivity) (by positivity) f2 f4 e ?_
    filter_upwards [he, e0] with x h1 h2
    rw [← h2, ← Complex.ofReal_sin]; exact_mod_cast h1
end Treschev
