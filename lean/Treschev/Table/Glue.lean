import Treschev.Table.Convex

/-! # A global support function with a given germ at 0

Let f be even and smooth near 0 with f(0) = 1, f''(0) = k ≥ 0. The function e(ψ) = √(1 + k sin²ψ) is the support function of an ellipse with the same
2-jet, and e + e'' = (1+k)/e³. We glue f to e in a small neighbourhood of 0. The correction is small in C², so the curvature stays positive. -/
open Set Filter
open scoped Topology ContDiff
namespace Treschev

theorem bump_data : ∃ (β : ℝ → ℝ) (C : ℝ), 0 ≤ C ∧ ContDiff ℝ ∞ β ∧ (∀ x, β (-x) = β x) ∧ (∀ x, |x| ≤ 1 → β x = 1) ∧ (∀ x, 2 ≤ |x| → β x = 0) ∧
    ∀ x, |β x| ≤ C ∧ |deriv β x| ≤ C ∧ |deriv (deriv β) x| ≤ C := by
  let B : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have h0 : ContDiff ℝ ∞ B := B.contDiff
  have h1 : ContDiff ℝ ∞ (deriv B) := (contDiff_infty_iff_deriv.mp h0).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv B)) := (contDiff_infty_iff_deriv.mp h1).2
  have c0 : HasCompactSupport B := B.hasCompactSupport
  obtain ⟨C0, H0⟩ := c0.exists_bound_of_continuous h0.continuous
  obtain ⟨C1, H1⟩ := c0.deriv.exists_bound_of_continuous h1.continuous
  obtain ⟨C2, H2⟩ := c0.deriv.deriv.exists_bound_of_continuous h2.continuous
  refine ⟨B, max C0 (max C1 C2), ((norm_nonneg _).trans (H0 0)).trans (le_max_left _ _), h0, B.neg, fun x hx => B.one_of_mem_closedBall (by simpa using hx),
    fun x hx => B.zero_of_le_dist (by simpa using hx), fun x => ⟨(H0 x).trans (le_max_left _ _),
      (H1 x).trans ((le_max_left _ _).trans (le_max_right _ _)), (H2 x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

theorem even_deriv {R : ℝ → ℝ} (h : ∀ x, R (-x) = R x) : deriv R 0 = 0 := by
  have : deriv (fun x => R (-x)) 0 = -deriv R (-0) := deriv_comp_neg R 0
  rw [show (fun x => R (-x)) = R from funext h, neg_zero] at this; linarith

theorem small {R : ℝ → ℝ} {r m : ℝ} (hr : 0 < r) (hR : ContDiffOn ℝ ∞ R (Metric.ball 0 r)) (ev : ∀ x, R (-x) = R x) (R0 : R 0 = 0)
    (R2 : deriv (deriv R) 0 = 0) (hm : 0 < m) :
    ∃ D : ℝ → ℝ, ContDiff ℝ ∞ D ∧ (∀ x, D (-x) = D x) ∧ D =ᶠ[𝓝 0] R ∧ (∀ x, 1 ≤ |x| → D =ᶠ[𝓝 x] 0) ∧ ∀ x, |D x + deriv (deriv D) x| < m := by
  obtain ⟨β, C, C0, sβ, eβ, β1, β2, bβ⟩ := bump_data
  have U : IsOpen (Metric.ball (0 : ℝ) r) := Metric.isOpen_ball
  obtain ⟨dR, sR1⟩ := (contDiffOn_infty_iff_deriv_of_isOpen U).mp hR
  obtain ⟨dR1, sR2⟩ := (contDiffOn_infty_iff_deriv_of_isOpen U).mp sR1
  have R1 := even_deriv ev
  set ε := m / (10 * C + 1) with hε
  have ε0 : 0 < ε := by positivity
  have εm : 10 * C * ε < m := by
    have : (10 * C + 1) * ε = m := by rw [hε]; field_simp
    linarith
  obtain ⟨η, η0, hη⟩ := Metric.continuousAt_iff.mp (sR2.continuousOn.continuousAt (U.mem_nhds (Metric.mem_ball_self hr))) ε ε0
  set δ := min r (min η 1) / 4 with hδ
  have δ0 : 0 < δ := by positivity
  have δr : 4 * δ ≤ r := by rw [hδ]; linarith [min_le_left r (min η 1)]
  have δη : 4 * δ ≤ η := by rw [hδ]; linarith [(min_le_right r (min η 1)).trans (min_le_left _ _)]
  have δ1 : 4 * δ ≤ 1 := by rw [hδ]; linarith [(min_le_right r (min η 1)).trans (min_le_right _ _)]
  have inU : ∀ x, |x| ≤ 2 * δ → x ∈ Metric.ball (0 : ℝ) r := fun x hx => by simp; linarith
  have z0 : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) (2 * δ) := by simp; positivity
  have b2 : ∀ x, |x| ≤ 2 * δ → |deriv (deriv R) x| ≤ ε := fun x hx => by
    have := hη (x := x) (by simp; linarith)
    rw [R2, dist_zero_right] at this; exact this.le
  have b1 : ∀ x, |x| ≤ 2 * δ → |deriv R x| ≤ ε * (2 * δ) := fun x hx => by
    have := (convex_closedBall (0 : ℝ) (2 * δ)).norm_image_sub_le_of_norm_deriv_le (f := deriv R) (C := ε)
      (fun y hy => (dR1 y (inU y (by simpa using hy))).differentiableAt (U.mem_nhds (inU y (by simpa using hy))))
      (fun y hy => b2 y (by simpa using hy)) z0 (show x ∈ _ by simpa using hx)
    rw [R1, sub_zero, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hx ε0.le)
  have b0 : ∀ x, |x| ≤ 2 * δ → |R x| ≤ ε * (2 * δ) * (2 * δ) := fun x hx => by
    have := (convex_closedBall (0 : ℝ) (2 * δ)).norm_image_sub_le_of_norm_deriv_le (f := R) (C := ε * (2 * δ))
      (fun y hy => (dR y (inU y (by simpa using hy))).differentiableAt (U.mem_nhds (inU y (by simpa using hy))))
      (fun y hy => b1 y (by simpa using hy)) z0 (show x ∈ _ by simpa using hx)
    rw [R0, sub_zero, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  set D : ℝ → ℝ := fun x => β (x / δ) * R x with hD
  have far : ∀ x, 2 * δ < |x| → D =ᶠ[𝓝 x] 0 := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    simp only [hD, Pi.zero_apply]
    rw [β2 _ (by rw [abs_div, abs_of_pos δ0, le_div_iff₀ δ0]; exact (le_of_lt hy)), zero_mul]
  have sc : ContDiff ℝ ∞ fun x : ℝ => x / δ := contDiff_id.div_const δ
  refine ⟨D, contDiff_iff_contDiffAt.mpr fun x => ?_, fun x => by simp only [hD]; rw [neg_div, eβ, ev], ?_, fun x hx => far x (by linarith), fun x => ?_⟩
  · by_cases hx : |x| ≤ 2 * δ
    · exact (sβ.comp sc).contDiffAt.mul (hR.contDiffAt (U.mem_nhds (inU x hx)))
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (far x (not_le.mp hx))
  · filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (show |(0 : ℝ)| < δ by simpa using δ0)] with y hy
    simp only [hD]
    rw [β1 _ (by rw [abs_div, abs_of_pos δ0, div_le_one δ0]; exact le_of_lt hy), one_mul]
  · by_cases hx : |x| ≤ 2 * δ
    · have hxU := inU x hx
      have dd : ∀ y, HasDerivAt (fun x : ℝ => x / δ) (1 / δ) y := fun y => (hasDerivAt_id y).div_const δ
      have d1 : ∀ y ∈ Metric.ball (0 : ℝ) r, HasDerivAt D (deriv β (y / δ) * (1 / δ) * R y + β (y / δ) * deriv R y) y := fun y hy =>
        ((sβ.differentiable (by simp) _).hasDerivAt.comp y (dd y)).mul ((dR y hy).differentiableAt (U.mem_nhds hy)).hasDerivAt
      have sβ1 := (contDiff_infty_iff_deriv.mp sβ).2
      have d2 : HasDerivAt (fun y => deriv β (y / δ) * (1 / δ) * R y + β (y / δ) * deriv R y)
          ((deriv (deriv β) (x / δ) * (1 / δ) * (1 / δ) * R x + deriv β (x / δ) * (1 / δ) * deriv R x) +
            (deriv β (x / δ) * (1 / δ) * deriv R x + β (x / δ) * deriv (deriv R) x)) x :=
        ((((sβ1.differentiable (by simp) _).hasDerivAt.comp x (dd x)).mul_const (1 / δ)).mul ((dR x hxU).differentiableAt (U.mem_nhds hxU)).hasDerivAt).add
          (((sβ.differentiable (by simp) _).hasDerivAt.comp x (dd x)).mul ((dR1 x hxU).differentiableAt (U.mem_nhds hxU)).hasDerivAt)
      have e : deriv D =ᶠ[𝓝 x] fun y => deriv β (y / δ) * (1 / δ) * R y + β (y / δ) * deriv R y := by
        filter_upwards [U.mem_nhds hxU] with y hy using (d1 y hy).deriv
      rw [e.deriv_eq, d2.deriv]
      obtain ⟨B0, B1, B2⟩ := bβ (x / δ)
      have a0 := b0 x hx
      have a1 := b1 x hx
      have a2 := b2 x hx
      have t0 : |D x| ≤ C * ε := by
        rw [hD, abs_mul]
        calc |β (x / δ)| * |R x| ≤ C * (ε * (2 * δ) * (2 * δ)) := mul_le_mul B0 a0 (abs_nonneg _) C0
          _ = C * ε * (2 * δ) ^ 2 := by ring
          _ ≤ C * ε * 1 := by gcongr; nlinarith
          _ = _ := mul_one _
      have t1 : |deriv (deriv β) (x / δ) * (1 / δ) * (1 / δ) * R x| ≤ 4 * C * ε := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / δ)]
        calc _ ≤ C * (1 / δ) * (1 / δ) * (ε * (2 * δ) * (2 * δ)) := by gcongr
          _ = _ := by field_simp; ring
      have t2 : |deriv β (x / δ) * (1 / δ) * deriv R x| ≤ 2 * C * ε := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / δ)]
        calc _ ≤ C * (1 / δ) * (ε * (2 * δ)) := by gcongr
          _ = _ := by field_simp
      have t3 : |β (x / δ) * deriv (deriv R) x| ≤ C * ε := by rw [abs_mul]; gcongr
      rw [abs_le] at t0 t1 t2 t3
      rw [abs_lt]; constructor <;> linarith [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]
    · have f := far x (not_le.mp hx)
      have f1 : deriv D =ᶠ[𝓝 x] deriv 0 := f.deriv
      rw [f1.deriv_eq, f.eq_of_nhds]
      simpa using hm

/-! ### The ellipse -/
section ell
variable {k : ℝ} (hk : 0 ≤ k)
/-- the support function of the ellipse with half-axes 1 and √(1+k) -/
noncomputable def ell (k ψ : ℝ) : ℝ := √(1 + k * Real.sin ψ ^ 2)
include hk
theorem ell_pos (ψ : ℝ) : 0 < ell k ψ := Real.sqrt_pos.mpr (by positivity)
theorem ell_sq (ψ : ℝ) : ell k ψ ^ 2 = 1 + k * Real.sin ψ ^ 2 := Real.sq_sqrt (by positivity)
theorem ell_smooth : ContDiff ℝ ∞ (ell k) :=
  (contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.pow 2))).sqrt fun ψ => by positivity
theorem ell_d1 (ψ : ℝ) : HasDerivAt (ell k) (k * Real.sin ψ * Real.cos ψ / ell k ψ) ψ := by
  have := ((((Real.hasDerivAt_sin ψ).pow 2).const_mul k).const_add 1).sqrt (by
    have : 0 ≤ k * Real.sin ψ ^ 2 := by positivity
    simp only [Pi.pow_apply]; linarith)
  refine HasDerivAt.congr_deriv this ?_
  have p := (ell_pos hk ψ).ne'
  simp only [Pi.pow_apply]
  rw [show √(1 + k * Real.sin ψ ^ 2) = ell k ψ from rfl]
  field_simp; norm_num; ring
theorem ell_d2 (ψ : ℝ) : ell k ψ + deriv (deriv (ell k)) ψ = (1 + k) / ell k ψ ^ 3 := by
  have p := (ell_pos hk ψ).ne'
  have := (((Real.hasDerivAt_sin ψ).const_mul k).mul (Real.hasDerivAt_cos ψ)).div (ell_d1 hk ψ) p
  rw [show deriv (ell k) = fun ψ => k * Real.sin ψ * Real.cos ψ / ell k ψ from funext fun ψ => (ell_d1 hk ψ).deriv]
  rw [show deriv (fun ψ => k * Real.sin ψ * Real.cos ψ / ell k ψ) ψ = _ from this.deriv]
  have e := ell_sq hk ψ
  have s := Real.sin_sq_add_cos_sq ψ
  simp only [Pi.mul_apply]
  field_simp
  linear_combination (ell k ψ ^ 2 + 1 + k * Real.sin ψ ^ 2 + k * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2)) * e + (k + k ^ 2 * Real.sin ψ ^ 2 - k ^ 2 * Real.sin ψ ^ 2) * s
theorem ell_ge (ψ : ℝ) : (1 + k) / √(1 + k) ^ 3 ≤ ell k ψ + deriv (deriv (ell k)) ψ := by
  rw [ell_d2 hk]
  have p := ell_pos hk ψ
  gcongr
  exact Real.sqrt_le_sqrt (by nlinarith [Real.sin_sq_le_one ψ])
end ell

/-- **The table.** -/
theorem exists_support {f : ℝ → ℝ} {r k : ℝ} (hr : 0 < r) (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 r)) (ev : ∀ x, f (-x) = f x) (f0 : f 0 = 1)
    (hk : 0 ≤ k) (f2 : deriv (deriv f) 0 = k) : ∃ g, Supp g ∧ g =ᶠ[𝓝 0] f := by
  have U : IsOpen (Metric.ball (0 : ℝ) r) := Metric.isOpen_ball
  have m0 := Metric.mem_ball_self (x := (0 : ℝ)) hr
  obtain ⟨df, sf1⟩ := (contDiffOn_infty_iff_deriv_of_isOpen U).mp hf
  obtain ⟨df1, -⟩ := (contDiffOn_infty_iff_deriv_of_isOpen U).mp sf1
  have es := ell_smooth hk
  have es1 := (contDiff_infty_iff_deriv.mp es).2
  have e00 : ell k 0 = 1 := by simp [ell]
  have eev : ∀ x, ell k (-x) = ell k x := fun x => by simp [ell]
  have eper : ∀ x, ell k (x + Real.pi) = ell k x := fun x => by simp [ell]
  have e2 : deriv (deriv (ell k)) 0 = k := by have := ell_d2 hk 0; rw [e00] at this; linarith
  obtain ⟨D, sD, De, D0, Dz, Db⟩ := small (R := fun x => f x - ell k x) (m := (1 + k) / √(1 + k) ^ 3) hr (hf.sub es.contDiffOn)
    (fun x => by rw [ev, eev]) (by rw [f0, e00, sub_self]) (by
      have : deriv (fun x => f x - ell k x) =ᶠ[𝓝 0] fun x => deriv f x - deriv (ell k) x := by
        filter_upwards [U.mem_nhds m0] with x hx
        exact deriv_fun_sub ((df x hx).differentiableAt (U.mem_nhds hx)) (es.differentiable (by simp) x)
      rw [this.deriv_eq, deriv_fun_sub ((df1 0 m0).differentiableAt (U.mem_nhds m0)) (es1.differentiable (by simp) 0), f2, e2, sub_self]) (by positivity)
  set A : ℝ → ℝ := fun ψ => Real.arcsin (Real.sin ψ) with hA
  have Ac : Continuous A := Real.continuous_arcsin.comp Real.continuous_sin
  set g : ℝ → ℝ := fun ψ => ell k ψ + D (A ψ) with hg
  have Aid : ∀ x, |x| < Real.pi / 2 → A =ᶠ[𝓝 x] id := fun x hx => by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    have := abs_lt.mp (show |y| < _ from hy)
    exact Real.arcsin_sin this.1.le this.2.le
  have two := Real.pi_gt_three
  have Az : ∀ x, Real.cos x = 0 → (fun ψ => D (A ψ)) =ᶠ[𝓝 x] 0 := fun x hx => by
    have : 1 ≤ |A x| := by
      have s := Real.sin_sq_add_cos_sq x
      rw [hx] at s
      have : Real.sin x = 1 ∨ Real.sin x = -1 := by
        have : (Real.sin x - 1) * (Real.sin x + 1) = 0 := by linear_combination s
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      simp only [hA]
      rcases this with h | h <;> rw [h]
      · rw [Real.arcsin_one, abs_of_pos (by positivity)]; linarith
      · rw [Real.arcsin_neg_one, abs_neg, abs_of_pos (by positivity)]; linarith
    exact Ac.continuousAt.eventually (Dz _ this)
  have near : ∀ x, |x| < Real.pi / 2 → g =ᶠ[𝓝 x] fun ψ => ell k ψ + D ψ := fun x hx => by
    filter_upwards [Aid x hx] with y hy using by simp only [hg, hy, id]
  have gper : ∀ x, g (x + Real.pi) = g x := fun x => by
    simp only [hg, hA, eper, Real.sin_add_pi, Real.arcsin_neg, De]
  have dper : ∀ {h : ℝ → ℝ}, Function.Periodic h Real.pi → Function.Periodic (deriv h) Real.pi := fun {h} hp x => by
    rw [← deriv_comp_add_const]; congr 1; exact funext hp
  refine ⟨g, ⟨contDiff_iff_contDiffAt.mpr fun x => es.contDiffAt.add ?_, fun x => ?_, gper, fun x => ?_⟩, ?_⟩
  · by_cases hx : Real.cos x = 0
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Az x hx)
    · refine sD.contDiffAt.comp x (ContDiffAt.comp (g := Real.arcsin) (f := Real.sin) x
        (Real.contDiffAt_arcsin (fun h => hx ?_) (fun h => hx ?_)) Real.contDiff_sin.contDiffAt)
      · have := Real.sin_sq_add_cos_sq x; rw [h] at this; exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
      · have := Real.sin_sq_add_cos_sq x; rw [h] at this; exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  · simp only [hg, hA, eev, Real.sin_neg, Real.arcsin_neg, De]
  · have P : Function.Periodic (fun x => g x + deriv (deriv g) x) Real.pi := fun x => by
      simp only [gper x, dper (dper gper) x]
    obtain ⟨y, hy, e⟩ := P.exists_mem_Ioc Real.pi_pos x (-(Real.pi / 2))
    rw [show g x + deriv (deriv g) x = g y + deriv (deriv g) y from e]
    have lo := ell_ge hk y
    rcases lt_or_eq_of_le (show y ≤ Real.pi / 2 by linarith [hy.2]) with h | h
    · have n := near y (abs_lt.mpr ⟨hy.1, h⟩)
      have n1 : deriv g =ᶠ[𝓝 y] fun ψ => deriv (ell k) ψ + deriv D ψ := by
        refine n.deriv.trans (Eventually.of_forall fun z => ?_)
        exact deriv_fun_add (es.differentiable (by simp) z) (sD.differentiable (by simp) z)
      rw [n1.deriv_eq, n.eq_of_nhds, deriv_fun_add (es1.differentiable (by simp) y) ((contDiff_infty_iff_deriv.mp sD).2.differentiable (by simp) y)]
      linarith [(abs_lt.mp (Db y)).1]
    · have n : g =ᶠ[𝓝 y] ell k := by
        filter_upwards [Az y (by rw [h, Real.cos_pi_div_two])] with z hz using by simp only [hg]; rw [hz]; simp
      rw [n.deriv.deriv_eq, n.eq_of_nhds]
      exact lt_of_lt_of_le (by positivity) lo
  · filter_upwards [near 0 (by simp; positivity), D0] with x h1 h2
    rw [h1, h2]; ring
end Treschev
