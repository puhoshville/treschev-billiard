import Mathlib

/-! # The convex domain with a given support function

`g` is a support function with `g + g'' > 0`. We use the complex plane as ℝ². The domain is
`body g = {x | ∀ ψ, Re(x e^{-iψ}) ≤ g ψ}` and the boundary point with the outward normal e^{iψ} is `bd g ψ = (g ψ + i g'(ψ)) e^{iψ}`. -/
open Set Complex
open scoped Topology ContDiff
namespace Treschev

/-- unit vector -/
noncomputable def u (a : ℝ) : ℂ := exp (a * I)
/-- the height of x in the direction ψ -/
noncomputable def ht (x : ℂ) (ψ : ℝ) : ℝ := x.re * Real.cos ψ + x.im * Real.sin ψ

theorem u_re (a : ℝ) : (u a).re = Real.cos a := by rw [u, exp_ofReal_mul_I_re]
theorem u_im (a : ℝ) : (u a).im = Real.sin a := by rw [u, exp_ofReal_mul_I_im]
theorem u_add (a b : ℝ) : u (a + b) = u a * u b := by rw [u, u, u, ← exp_add]; congr 1; push_cast; ring
theorem u_ne (a : ℝ) : u a ≠ 0 := exp_ne_zero _
theorem u_norm (a : ℝ) : ‖u a‖ = 1 := norm_exp_ofReal_mul_I a
theorem u_pi : u Real.pi = -1 := by rw [u, exp_pi_mul_I]
theorem u_neg (a : ℝ) : u (-a) = (starRingEnd ℂ) (u a) := by
  apply Complex.ext <;> simp [u_re, u_im]
theorem ht_eq (x : ℂ) (ψ : ℝ) : ht x ψ = (x * u (-ψ)).re := by rw [mul_re, u_re, u_im, ht]; simp

/-- the boundary curve -/
noncomputable def bd (g : ℝ → ℝ) (ψ : ℝ) : ℂ := ((g ψ : ℂ) + deriv g ψ * I) * u ψ
/-- the domain -/
def body (g : ℝ → ℝ) : Set ℂ := {x | ∀ ψ, ht x ψ ≤ g ψ}

/-- The hypotheses on a support function of a table symmetric in both axes. -/
structure Supp (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  even : ∀ ψ, g (-ψ) = g ψ
  per : ∀ ψ, g (ψ + Real.pi) = g ψ
  curv : ∀ ψ, 0 < g ψ + deriv (deriv g) ψ

variable {g : ℝ → ℝ}
theorem bd_re (ψ : ℝ) : (bd g ψ).re = g ψ * Real.cos ψ - deriv g ψ * Real.sin ψ := by simp [bd, u_re, u_im]
theorem bd_im (ψ : ℝ) : (bd g ψ).im = g ψ * Real.sin ψ + deriv g ψ * Real.cos ψ := by simp [bd, u_re, u_im]
theorem ht_bd (φ ψ : ℝ) : ht (bd g φ) ψ = g φ * Real.cos (φ - ψ) - deriv g φ * Real.sin (φ - ψ) := by
  rw [ht, bd_re, bd_im, Real.cos_sub, Real.sin_sub]; ring
theorem ht_add (x y : ℂ) (ψ : ℝ) : ht (x + y) ψ = ht x ψ + ht y ψ := by simp [ht]; ring
theorem ht_smul (a : ℝ) (y : ℂ) (ψ : ℝ) : ht (a • y) ψ = a * ht y ψ := by simp [ht]; ring
theorem ht_neg (y : ℂ) (ψ : ℝ) : ht (-y) ψ = -ht y ψ := by simp [ht]; ring
theorem ht_u (ψ : ℝ) : ht (u ψ) ψ = 1 := by rw [ht, u_re, u_im]; nlinarith [Real.sin_sq_add_cos_sq ψ]
theorem ht_cx (ψ : ℝ) : Continuous fun x => ht x ψ := by
  have a := continuous_re; have b := continuous_im
  unfold ht; exact (a.mul continuous_const).add (b.mul continuous_const)
theorem ht_cp (x : ℂ) : Continuous (ht x) := by
  have a := Real.continuous_cos; have b := Real.continuous_sin
  unfold ht; exact (continuous_const.mul a).add (continuous_const.mul b)
theorem ht_deriv (x : ℂ) (ψ : ℝ) : HasDerivAt (ht x) (x.im * Real.cos ψ - x.re * Real.sin ψ) ψ := by
  have := ((Real.hasDerivAt_cos ψ).const_mul x.re).add ((Real.hasDerivAt_sin ψ).const_mul x.im)
  refine HasDerivAt.congr_deriv this (by ring)
theorem ht_le_norm (x : ℂ) (ψ : ℝ) : ht x ψ ≤ ‖x‖ := by
  rw [ht_eq]; refine (re_le_norm _).trans ?_; rw [norm_mul, u_norm, mul_one]
theorem ht_two_pi (x : ℂ) (ψ : ℝ) : ht x (ψ + 2 * Real.pi) = ht x ψ := by rw [ht, ht, Real.cos_add_two_pi, Real.sin_add_two_pi]

namespace Supp
variable (hg : Supp g)
include hg
theorem d0 (ψ : ℝ) : HasDerivAt g (deriv g ψ) ψ := (hg.smooth.differentiable (by simp) ψ).hasDerivAt
theorem smooth' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg.smooth).2
theorem d1 (ψ : ℝ) : HasDerivAt (deriv g) (deriv (deriv g) ψ) ψ := (hg.smooth'.differentiable (by simp) ψ).hasDerivAt
theorem per2 (ψ : ℝ) : g (ψ + 2 * Real.pi) = g ψ := by rw [show ψ + 2 * Real.pi = ψ + Real.pi + Real.pi by ring, hg.per, hg.per]
theorem dper (ψ : ℝ) : deriv g (ψ + Real.pi) = deriv g ψ := by
  rw [← deriv_comp_add_const]; congr 1; exact funext hg.per
theorem deven (ψ : ℝ) : deriv g (-ψ) = -deriv g ψ := by
  have : deriv (fun x => g (-x)) ψ = -deriv g (-ψ) := deriv_comp_neg g ψ
  rw [show (fun x => g (-x)) = g from funext hg.even] at this; rw [this, neg_neg]
theorem bd_pi (ψ : ℝ) : bd g (ψ + Real.pi) = -bd g ψ := by rw [bd, bd, hg.per, hg.dper, u_add, u_pi]; ring
theorem bd_neg (ψ : ℝ) : bd g (-ψ) = (starRingEnd ℂ) (bd g ψ) := by
  rw [bd, bd, hg.even, hg.deven, u_neg]; simp; 
theorem bd_two_pi (ψ : ℝ) : bd g (ψ + 2 * Real.pi) = bd g ψ := by
  rw [show ψ + 2 * Real.pi = ψ + Real.pi + Real.pi by ring, hg.bd_pi, hg.bd_pi, neg_neg]
theorem bd_smooth : ContDiff ℝ ∞ (bd g) := by
  have h1 := hg.smooth
  have h2 := hg.smooth'
  have a : ContDiff ℝ ∞ fun ψ => (g ψ : ℂ) := ofRealCLM.contDiff.comp h1
  have b : ContDiff ℝ ∞ fun ψ => ((deriv g ψ : ℝ) : ℂ) := ofRealCLM.contDiff.comp h2
  have c : ContDiff ℝ ∞ u := by
    have : ContDiff ℝ ∞ fun ψ : ℝ => (ψ : ℂ) := ofRealCLM.contDiff
    unfold u; fun_prop
  unfold bd; exact (a.add (b.mul contDiff_const)).mul c
theorem bd_deriv (ψ : ℝ) : HasDerivAt (bd g) ((g ψ + deriv (deriv g) ψ : ℝ) * (I * u ψ)) ψ := by
  have hu : HasDerivAt u (u ψ * I) ψ := by
    have : HasDerivAt (fun x : ℝ => (x : ℂ) * I) (1 * I) ψ := (ofRealCLM.hasDerivAt (x := ψ)).mul_const I
    have := this.cexp; rw [one_mul] at this; exact this
  have := ((hg.d0 ψ).ofReal_comp.add ((hg.d1 ψ).ofReal_comp.mul_const I)).mul hu
  refine HasDerivAt.congr_deriv this ?_
  simp only [Pi.add_apply]; push_cast
  linear_combination (((deriv g ψ : ℝ) : ℂ) * u ψ) * I_sq
theorem bd_deriv_ne (ψ : ℝ) : deriv (bd g) ψ ≠ 0 := by
  rw [(hg.bd_deriv ψ).deriv]
  exact mul_ne_zero (by exact_mod_cast (hg.curv ψ).ne') (mul_ne_zero I_ne_zero (u_ne ψ))

/-- Strict support inequality, half a turn. -/
theorem lt_aux (φ ψ : ℝ) (hne : ψ ≠ φ) (h' : |ψ - φ| ≤ Real.pi) : ht (bd g φ) ψ < g ψ := by
  set h := fun s => g s - ht (bd g φ) s with hh
  set h1 := fun s => deriv g s - ((bd g φ).im * Real.cos s - (bd g φ).re * Real.sin s) with hh1
  have D (s) : HasDerivAt h (h1 s) s := (hg.d0 s).sub (ht_deriv _ s)
  have D1 (s) : HasDerivAt h1 (deriv (deriv g) s + ht (bd g φ) s) s := by
    have := (hg.d1 s).sub (((Real.hasDerivAt_cos s).const_mul (bd g φ).im).sub ((Real.hasDerivAt_sin s).const_mul (bd g φ).re))
    convert this using 1; rw [ht]; ring
  set W := fun s => h1 s * Real.sin (ψ - s) + h s * Real.cos (ψ - s) with hW
  have DW (s) : HasDerivAt W ((g s + deriv (deriv g) s) * Real.sin (ψ - s)) s := by
    have e : HasDerivAt (fun s => ψ - s) (-1) s := by simpa using (hasDerivAt_id s).const_sub ψ
    have := ((D1 s).mul e.sin).add ((D s).mul e.cos)
    convert this using 1; simp only [hh]; ring
  have cW : Continuous W := continuous_iff_continuousAt.mpr fun s => (DW s).continuousAt
  have h00 : h φ = 0 := by simp [hh, ht_bd]
  have h10 : h1 φ = 0 := by
    simp only [hh1, bd_re, bd_im]; linear_combination (-deriv g φ) * Real.sin_sq_add_cos_sq φ
  have W0 : W φ = 0 := by simp [hW, h00, h10]
  have W1 : W ψ = g ψ - ht (bd g φ) ψ := by simp [hW, hh]
  have : 0 < W ψ := by
    rw [abs_le] at h'
    rcases lt_or_gt_of_ne hne with l | l
    · have := strictAntiOn_of_deriv_neg (convex_Icc ψ φ) cW.continuousOn fun s hs => by
        rw [interior_Icc] at hs
        rw [(DW s).deriv]
        exact mul_neg_of_pos_of_neg (hg.curv s) (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hs.1]) (by linarith [hs.2]))
      rw [← W0]; exact this (left_mem_Icc.mpr l.le) (right_mem_Icc.mpr l.le) l
    · have := strictMonoOn_of_deriv_pos (convex_Icc φ ψ) cW.continuousOn fun s hs => by
        rw [interior_Icc] at hs
        rw [(DW s).deriv]
        exact mul_pos (hg.curv s) (Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.2]) (by linarith [hs.1]))
      rw [← W0]; exact this (left_mem_Icc.mpr l.le) (right_mem_Icc.mpr l.le) l
  linarith

theorem per_int (ψ : ℝ) (n : ℤ) : g (ψ + n * (2 * Real.pi)) = g ψ :=
  (show Function.Periodic g (2 * Real.pi) from hg.per2).int_mul n ψ
theorem bd_int (ψ : ℝ) (n : ℤ) : bd g (ψ + n * (2 * Real.pi)) = bd g ψ :=
  (show Function.Periodic (bd g) (2 * Real.pi) from hg.bd_two_pi).int_mul n ψ

omit hg in
/-- reduce the difference of two angles to [-π,π] -/
theorem _root_.Treschev.exists_shift (φ ψ : ℝ) : ∃ n : ℤ, |ψ + n * (2 * Real.pi) - φ| ≤ Real.pi := by
  refine ⟨-toIocDiv Real.two_pi_pos (φ - Real.pi) ψ, ?_⟩
  have := toIocMod_mem_Ioc Real.two_pi_pos (φ - Real.pi) ψ
  rw [toIocMod, zsmul_eq_mul] at this
  rw [abs_le]; push_cast; constructor <;> linarith [this.1, this.2]

theorem le (φ ψ : ℝ) : ht (bd g φ) ψ ≤ g ψ := by
  obtain ⟨n, hn⟩ := Treschev.exists_shift φ ψ
  rw [← hg.per_int ψ n, ← (show Function.Periodic (ht (bd g φ)) (2 * Real.pi) from ht_two_pi _).int_mul n ψ]
  by_cases h : ψ + n * (2 * Real.pi) = φ
  · rw [h, ht_bd]; simp
  · exact (hg.lt_aux φ _ h hn).le
theorem eq_of (φ ψ : ℝ) (h : ht (bd g φ) ψ = g ψ) : ∃ n : ℤ, φ = ψ + n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := Treschev.exists_shift φ ψ
  refine ⟨n, by_contra fun hh => ?_⟩
  have := hg.lt_aux φ _ (Ne.symm hh) hn
  rw [hg.per_int ψ n, (show Function.Periodic (ht (bd g φ)) (2 * Real.pi) from ht_two_pi _).int_mul n ψ] at this
  exact this.ne h
omit hg in
theorem bd_ht (φ : ℝ) : ht (bd g φ) φ = g φ := by rw [ht_bd]; simp
theorem bd_mem (φ : ℝ) : bd g φ ∈ body g := hg.le φ
theorem neg_mem {x : ℂ} (h : x ∈ body g) : -x ∈ body g := fun ψ => by
  have := h (ψ + Real.pi)
  rw [hg.per, ht, Real.cos_add_pi, Real.sin_add_pi] at this
  rw [ht_neg, ht]; linarith
theorem conj_mem {x : ℂ} (h : x ∈ body g) : (starRingEnd ℂ) x ∈ body g := fun ψ => by
  have := h (-ψ)
  rw [hg.even, ht, Real.cos_neg, Real.sin_neg] at this
  rw [ht, conj_re, conj_im]; linarith

/-- a point of the domain that touches a support line is the boundary point -/
theorem touch {x : ℂ} (h : x ∈ body g) {ψ : ℝ} (e : ht x ψ = g ψ) : x = bd g ψ := by
  have m : IsLocalMin (fun s => g s - ht x s) ψ := Filter.Eventually.of_forall fun s => by
    simp only [e, sub_self]; linarith [h s]
  have := m.hasDerivAt_eq_zero ((hg.d0 ψ).sub (ht_deriv x ψ))
  have s := Real.sin_sq_add_cos_sq ψ
  rw [ht] at e
  apply Complex.ext
  · rw [bd_re]; linear_combination (-x.re) * s + Real.cos ψ * e + (-Real.sin ψ) * (sub_eq_zero.mp this).symm
  · rw [bd_im]; linear_combination (-x.im) * s + Real.sin ψ * e + (Real.cos ψ) * (sub_eq_zero.mp this).symm

omit hg in
theorem closed : IsClosed (body g) := by
  rw [body, ofPred_forall]
  exact isClosed_iInter fun ψ => isClosed_le (ht_cx ψ) continuous_const

theorem interior_of {x : ℂ} (h : ∀ ψ, ht x ψ < g ψ) : x ∈ interior (body g) := by
  have c : Continuous fun s => g s - ht x s := hg.smooth.continuous.sub (ht_cp x)
  obtain ⟨s, -, hs⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr Real.two_pi_pos.le) (f := fun s => g s - ht x s) c.continuousOn
  set m := g s - ht x s
  have m0 : 0 < m := sub_pos.mpr (h s)
  have H : ∀ ψ, m ≤ g ψ - ht x ψ := fun ψ => by
    have P : Function.Periodic (fun s => g s - ht x s) (2 * Real.pi) := fun s => by simp only [hg.per2, ht_two_pi]
    obtain ⟨y, hy, e⟩ := P.exists_mem_Ico₀ Real.two_pi_pos ψ
    rw [show g ψ - ht x ψ = g y - ht x y from e]; exact hs ⟨hy.1, hy.2.le⟩
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [Metric.ball_mem_nhds x m0] with y hy ψ
  have a := ht_le_norm (y - x) ψ
  have b : ht y ψ = ht (y - x) ψ + ht x ψ := by rw [← ht_add]; congr 1; ring
  rw [Metric.mem_ball, dist_eq_norm] at hy
  linarith [H ψ]

theorem frontier_eq : frontier (body g) = range (bd g) := by
  rw [closed.frontier_eq]
  apply Subset.antisymm
  · rintro x ⟨hx, hi⟩
    by_contra hh
    refine hi (hg.interior_of fun ψ => lt_of_le_of_ne (hx ψ) fun e => hh ⟨ψ, (hg.touch hx e).symm⟩)
  · rintro _ ⟨φ, rfl⟩
    refine ⟨hg.bd_mem φ, fun hi => ?_⟩
    have c : Filter.Tendsto (fun t : ℝ => bd g φ + t • u φ) (𝓝[>] 0) (𝓝 (bd g φ)) := by
      have : Continuous fun t : ℝ => bd g φ + t • u φ := by fun_prop
      have := this.tendsto 0; simp only [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht1, ht2⟩ := ((c.eventually (mem_interior_iff_mem_nhds.mp hi)).and self_mem_nhdsWithin).exists
    have := ht1 φ
    rw [ht_add, ht_smul, ht_u, bd_ht] at this
    have : 0 < t := ht2
    linarith

theorem compact : IsCompact (body g) := by
  refine Metric.isCompact_of_isClosed_isBounded closed ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨g 0 + g (Real.pi / 2), fun x hx => ?_⟩)
  rw [mem_closedBall_zero_iff]
  have a := hx 0
  have b := hg.neg_mem hx 0
  have c := hx (Real.pi / 2)
  have d := hg.neg_mem hx (Real.pi / 2)
  simp only [ht, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, neg_re, neg_im] at a b c d
  refine (norm_le_abs_re_add_abs_im x).trans (add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩))

theorem strict : StrictConvex ℝ (body g) := fun x hx y hy hxy a b ha hb hab => by
  refine hg.interior_of fun ψ => ?_
  rw [ht_add, ht_smul, ht_smul]
  by_contra h
  rw [not_lt] at h
  have h1 := hx ψ
  have h2 := hy ψ
  have e1 : ht x ψ = g ψ := le_antisymm h1 (by
    by_contra l
    rw [not_le] at l
    have q1 := mul_le_mul_of_nonneg_left h1 ha.le
    have q2 := mul_le_mul_of_nonneg_left h2 hb.le
    have q3 : (a + b) * g ψ = g ψ := by rw [hab, one_mul]
    have := mul_lt_mul_of_pos_left l ha; linarith)
  have e2 : ht y ψ = g ψ := le_antisymm h2 (by
    by_contra l
    rw [not_le] at l
    have q1 := mul_le_mul_of_nonneg_left h1 ha.le
    have q2 := mul_le_mul_of_nonneg_left h2 hb.le
    have q3 : (a + b) * g ψ = g ψ := by rw [hab, one_mul]
    have := mul_lt_mul_of_pos_left l hb; linarith)
  exact hxy ((hg.touch hx e1).trans (hg.touch hy e2).symm)

theorem pos (ψ : ℝ) : 0 < g ψ := by
  have := hg.lt_aux (ψ + Real.pi) ψ (by linarith [Real.pi_pos]) (by rw [show ψ - (ψ + Real.pi) = -Real.pi by ring, abs_neg, abs_of_pos Real.pi_pos])
  rw [hg.bd_pi, ht_neg, bd_ht] at this; linarith
theorem zero_mem : (0 : ℂ) ∈ interior (body g) := hg.interior_of fun ψ => by simpa [ht] using hg.pos ψ

theorem inj {φ ψ : ℝ} (h : bd g φ = bd g ψ) : ∃ n : ℤ, φ = ψ + n * (2 * Real.pi) := hg.eq_of φ ψ (by rw [h, bd_ht])
theorem injOn : InjOn (bd g) (Ico 0 (2 * Real.pi)) := fun φ h1 ψ h2 e => by
  obtain ⟨n, hn⟩ := hg.inj e
  have p := Real.pi_pos
  have : n = 0 := by
    have a : (n : ℝ) < 1 := by by_contra! l; nlinarith [h1.2, h2.1]
    have b : (-1 : ℝ) < n := by by_contra! l; nlinarith [h1.1, h2.2]
    have a' : n < 1 := by exact_mod_cast a
    have b' : -1 < n := by exact_mod_cast b
    omega
  rw [hn, this]; simp
end Supp
end Treschev
