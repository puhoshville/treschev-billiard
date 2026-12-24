import Treschev.Table.Chord

/-! # Arcs of conics

If a conic contains the arcs γ(ψ) and -γ(ψ) for small ψ, then g² = 1 + e sin² near 0. -/
open Set Complex Filter
open scoped Topology ContDiff
namespace Treschev
variable {g : ℝ → ℝ}

/-- A x² + B xy + C y² + D x + E y + F -/
def quad (A B C D E F : ℝ) (z : ℂ) : ℝ := A * z.re ^ 2 + B * (z.re * z.im) + C * z.im ^ 2 + D * z.re + E * z.im + F

theorem Supp.conic (hg : Supp g) (g0 : g 0 = 1) {A B C D E F : ℝ}
    (h : ∀ᶠ ψ in 𝓝 0, quad A B C D E F (bd g ψ) = 0 ∧ quad A B C D E F (-bd g ψ) = 0)
    (ne : ¬ (A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 ∧ F = 0)) : ∃ e : ℝ, ∀ᶠ ψ in 𝓝 0, g ψ ^ 2 = 1 + e * Real.sin ψ ^ 2 := by
  have dg0 : deriv g 0 = 0 := by have := hg.deven 0; rw [neg_zero] at this; linarith
  have b0 : bd g 0 = 1 := by rw [bd, g0, dg0]; simp [u]
  have hneg : ∀ᶠ ψ in 𝓝 (0 : ℝ), quad A B C D E F (bd g (-ψ)) = 0 ∧ quad A B C D E F (-bd g (-ψ)) = 0 := by
    have : Tendsto (fun ψ : ℝ => -ψ) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg (G := ℝ)).tendsto 0
    exact this.eventually h
  have cre : Continuous fun ψ => (bd g ψ).re := continuous_re.comp hg.bd_smooth.continuous
  have pre : ∀ᶠ ψ in 𝓝 (0 : ℝ), 0 < (bd g ψ).re := cre.continuousAt.eventually (lt_mem_nhds (show 0 < (bd g 0).re by rw [b0]; simp))
  have all : ∀ᶠ ψ in 𝓝 (0 : ℝ), A * (bd g ψ).re ^ 2 + C * (bd g ψ).im ^ 2 + F = 0 ∧ B * (bd g ψ).im = 0 ∧ D = 0 ∧ E * (bd g ψ).im = 0 := by
    filter_upwards [h, hneg, pre] with ψ ⟨h1, h2⟩ ⟨h3, h4⟩ p
    rw [hg.bd_neg] at h3 h4
    simp only [quad, neg_re, neg_im, conj_re, conj_im] at h1 h2 h3 h4
    refine ⟨by linear_combination (h1 + h2 + h3 + h4) / 4, ?_, ?_, by linear_combination (h1 - h2 - h3 + h4) / 4⟩
    · exact (mul_eq_zero.mp (show (bd g ψ).re * (B * (bd g ψ).im) = 0 by linear_combination (h1 + h2 - h3 - h4) / 4)).resolve_left p.ne'
    · exact (mul_eq_zero.mp (show (bd g ψ).re * D = 0 by linear_combination (h1 - h2 + h3 - h4) / 4)).resolve_left p.ne'
  -- a point with y ≠ 0
  have small : ∀ᶠ ψ in 𝓝 (0 : ℝ), |ψ| < 1 := (isOpen_lt continuous_abs continuous_const).mem_nhds (by simp)
  have ine : ∀ ψ : ℝ, |ψ| < 1 → ψ ≠ 0 → (bd g ψ).im ≠ 0 := fun ψ h1 h0 hi => by
    have : bd g (-ψ) = bd g ψ := by rw [hg.bd_neg]; exact conj_eq_iff_im.mpr hi
    obtain ⟨n, hn⟩ := hg.inj this
    have p := Real.pi_gt_three
    rw [abs_lt] at h1
    have a : (n : ℝ) < 1 := by by_contra! l; nlinarith
    have b : (-1 : ℝ) < n := by by_contra! l; nlinarith
    have a' : n < 1 := by exact_mod_cast a
    have b' : -1 < n := by exact_mod_cast b
    have : n = 0 := by omega
    rw [this] at hn; simp at hn; exact h0 (by linarith)
  obtain ⟨ψ1, ⟨hall, hs⟩, hne⟩ := (((all.and small).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
  have y1 := ine ψ1 hs hne
  obtain ⟨hq, hB, hD, hE⟩ := hall
  have hB := (mul_eq_zero.mp hB).resolve_right y1
  have hE := (mul_eq_zero.mp hE).resolve_right y1
  have hF : A + F = 0 := by have := all.self_of_nhds.1; rw [b0] at this; simpa using this
  have A0 : A ≠ 0 := fun hA => by
    have hF' : F = 0 := by linarith
    rw [hA, hF'] at hq
    have : C = 0 := by simpa [y1] using hq
    exact ne ⟨hA, hB, this, hD, hE, hF'⟩
  set c := C / A with hc
  have cir : ∀ᶠ ψ in 𝓝 (0 : ℝ), (bd g ψ).re ^ 2 + c * (bd g ψ).im ^ 2 = 1 := by
    filter_upwards [all] with ψ h
    rw [hc]; field_simp; linear_combination h.1 - hF
  have dcir : ∀ᶠ ψ in 𝓝 (0 : ℝ), (bd g ψ).re * Real.sin ψ = c * (bd g ψ).im * Real.cos ψ := by
    filter_upwards [cir.eventually_nhds] with ψ h
    have d := hg.bd_deriv ψ
    set P := g ψ + deriv (deriv g) ψ with hP
    have dr : HasDerivAt (fun ψ => (bd g ψ).re) (-(P * Real.sin ψ)) ψ := by
      refine (reCLM.hasFDerivAt.comp_hasDerivAt ψ d).congr_deriv ?_
      simp [u_re, u_im]
    have di : HasDerivAt (fun ψ => (bd g ψ).im) (P * Real.cos ψ) ψ := by
      refine (imCLM.hasFDerivAt.comp_hasDerivAt ψ d).congr_deriv ?_
      simp [u_re, u_im]
    have e1 := (dr.pow 2).add ((di.pow 2).const_mul c)
    have e2 : HasDerivAt ((fun ψ => (bd g ψ).re) ^ 2 + fun y => c * ((fun ψ => (bd g ψ).im) ^ 2) y) 0 ψ :=
      (hasDerivAt_const ψ (1 : ℝ)).congr_of_eventuallyEq h
    have := e1.unique e2
    have p : P ≠ 0 := (hg.curv ψ).ne'
    have : P * ((bd g ψ).re * Real.sin ψ - c * (bd g ψ).im * Real.cos ψ) = 0 := by
      norm_num at this; linear_combination -this / 2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left p)
  have c0 : c ≠ 0 := fun h0 => by
    obtain ⟨ψ, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := ((((dcir.and pre).and small).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
    rw [h0, zero_mul, zero_mul] at h1
    have s0 := (mul_eq_zero.mp h1).resolve_left h2.ne'
    have p := Real.pi_gt_three
    rw [abs_lt] at h3
    exact h4 ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp s0)
  refine ⟨1 / c - 1, ?_⟩
  filter_upwards [cir, dcir] with ψ h1 h2
  have e : g ψ = (bd g ψ).re * Real.cos ψ + (bd g ψ).im * Real.sin ψ := (bd_ht ψ).symm
  have s := Real.sin_sq_add_cos_sq ψ
  have a : (bd g ψ).re * g ψ = Real.cos ψ := by rw [e]; linear_combination Real.cos ψ * h1 + (bd g ψ).im * h2
  have b : c * (bd g ψ).im * g ψ = Real.sin ψ := by rw [e]; linear_combination Real.sin ψ * h1 - (bd g ψ).re * h2
  have b' : (bd g ψ).im * g ψ = Real.sin ψ / c := by rw [← b]; field_simp
  calc g ψ ^ 2 = (bd g ψ).re * g ψ * Real.cos ψ + (bd g ψ).im * g ψ * Real.sin ψ := by rw [e]; ring
    _ = _ := by rw [a, b']; field_simp; linear_combination c * s

/-- An ellipse (the image of the unit circle under an affine bijection of the plane) lies on a conic. -/
theorem ellipse_quad (T : ℂ ≃ᵃ[ℝ] ℂ) : ∃ A B C D E F : ℝ, ¬ (A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 ∧ F = 0) ∧
    ∀ z ∈ T '' Metric.sphere 0 1, quad A B C D E F z = 0 := by
  set v := T.symm.linear 1
  set w := T.symm.linear I
  set t := T.symm 0
  have ex : ∀ z : ℂ, T.symm z = z.re • v + z.im • w + t := fun z => by
    have h : T.symm z = T.symm.linear z + T.symm 0 := by
      have := T.symm.map_vadd 0 z; simpa using this
    have hz : z = z.re • (1 : ℂ) + z.im • I := by simp [Complex.re_add_im]
    rw [h]; conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul]
  refine ⟨v.re ^ 2 + v.im ^ 2, 2 * (v.re * w.re + v.im * w.im), w.re ^ 2 + w.im ^ 2, 2 * (v.re * t.re + v.im * t.im),
    2 * (w.re * t.re + w.im * t.im), t.re ^ 2 + t.im ^ 2 - 1, fun h => ?_, ?_⟩
  · have v0 : v = 0 := Complex.ext (by simp; nlinarith [h.1, sq_nonneg v.re, sq_nonneg v.im]) (by simp; nlinarith [h.1, sq_nonneg v.re, sq_nonneg v.im])
    exact one_ne_zero (T.symm.linear.injective (v0.trans (map_zero _).symm))
  · rintro _ ⟨x, hx, rfl⟩
    have := ex (T x)
    rw [T.symm_apply_apply] at this
    have n : x.re ^ 2 + x.im ^ 2 = 1 := by
      have : ‖x‖ = 1 := by simpa using hx
      have e := Complex.sq_norm x; rw [this, normSq_apply] at e; linarith
    have r := congrArg re this
    have i := congrArg im this
    simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul] at r i
    rw [r, i] at n
    rw [quad]; linear_combination n
end Treschev
