import Treschev.Table.Convex

/-! # The reflection law and the generating function

`Bounce Ω a x b` says that a, x, b are consecutive bounce points of a billiard trajectory in Ω. The definition uses only the set Ω. For
`Ω = body g` we derive the equation ∂₂S(t₋,t) + ∂₁S(t,t₊) = 0 with S(a,b) = g((a+b)/2) cos((a-b)/2) from it. -/
open Set Complex
open scoped Topology ContDiff
namespace Treschev

/-- the unit vector from p to q -/
noncomputable def dir (p q : ℂ) : ℂ := NormedSpace.normalize (q - p)
/-- The points a, x, b of the boundary are consecutive bounce points: there is an outward unit normal ν at x such that the direction of
the chord xb is the reflection of the direction of ax in the line orthogonal to ν. -/
def Bounce (Ω : Set ℂ) (a x b : ℂ) : Prop :=
  a ∈ frontier Ω ∧ x ∈ frontier Ω ∧ b ∈ frontier Ω ∧ a ≠ x ∧ x ≠ b ∧
    ∃ ν : ℂ, ‖ν‖ = 1 ∧ (∀ y ∈ Ω, inner ℝ ν (y - x) ≤ 0) ∧
      NormedSpace.normalize (b - x) = (Submodule.span ℝ {ν})ᗮ.reflection (NormedSpace.normalize (x - a))

theorem dir_def (p q : ℂ) : dir p q = (‖q - p‖⁻¹ : ℝ) • (q - p) := rfl
/-- the reflection written out -/
theorem refl_formula {ν : ℂ} (h : ‖ν‖ = 1) (v : ℂ) : (Submodule.span ℝ {ν})ᗮ.reflection v = v - (2 * inner ℝ ν v) • ν := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, h]
  simp [mul_smul, two_smul]
theorem bounce_def {Ω : Set ℂ} {a x b : ℂ} : Bounce Ω a x b ↔ a ∈ frontier Ω ∧ x ∈ frontier Ω ∧ b ∈ frontier Ω ∧ a ≠ x ∧ x ≠ b ∧
    ∃ ν : ℂ, ‖ν‖ = 1 ∧ (∀ y ∈ Ω, inner ℝ ν (y - x) ≤ 0) ∧ dir x b = dir a x - (2 * inner ℝ ν (dir a x)) • ν := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun ν => and_congr_right fun h => and_congr_right fun _ => ?_
  rw [refl_formula h]; rfl

/-- The generating function -/
noncomputable def S (f : ℝ → ℝ) (a b : ℝ) : ℝ := f ((a + b) / 2) * Real.cos ((a - b) / 2)

theorem u_arg {w : ℂ} (h : w ≠ 0) : dir 0 w = u (arg w) := by
  have := norm_mul_exp_arg_mul_I w
  have n : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  rw [dir_def, sub_zero, u, real_smul, ofReal_inv, inv_mul_eq_iff_eq_mul₀ n, this]
theorem inner_u (a b : ℝ) : inner ℝ (u a) (u b) = Real.cos (b - a) := by
  rw [Complex.inner, ← u_neg, ← u_add, u_re]; rfl
theorem exists_u {ν : ℂ} (h : ‖ν‖ = 1) : ∃ α, ν = u α := ⟨arg ν, by
  have := norm_mul_exp_arg_mul_I ν; rw [h, ofReal_one, one_mul] at this; exact this.symm⟩
theorem inner_ht (α : ℝ) (y : ℂ) : inner ℝ (u α) y = ht y α := by rw [Complex.inner, ← u_neg, ht_eq]
/-- the reflection of a unit vector -/
theorem refl_u (a n : ℝ) : u a - (2 * inner ℝ (u n) (u a)) • u n = -u (2 * n - a) := by
  rw [inner_u]
  have s := Real.sin_sq_add_cos_sq n
  apply Complex.ext
  · simp only [sub_re, smul_re, neg_re, u_re, smul_eq_mul]
    rw [Real.cos_sub, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul]; ring
  · simp only [sub_im, smul_im, neg_im, u_im, smul_eq_mul]
    rw [Real.cos_sub, Real.sin_sub, Real.cos_two_mul, Real.sin_two_mul]; linear_combination (-2 * Real.sin a) * s

theorem u_eq {a b : ℝ} (h : u a = u b) (hab : |a - b| < 2 * Real.pi) : a = b := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have e : a = b + n * (2 * Real.pi) := by
    have : ((a : ℝ) : ℂ) * I = ((b + n * (2 * Real.pi) : ℝ) : ℂ) * I := by rw [hn]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ I_ne_zero this
  have p := Real.pi_pos
  rw [e, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hab
  have : |(n : ℝ)| < 1 := by by_contra! l; nlinarith
  have : |n| < 1 := by exact_mod_cast this
  rw [e, Int.abs_lt_one_iff.mp this]; simp

variable {g : ℝ → ℝ}
namespace Supp
variable (hg : Supp g)
include hg

/-- the outward normal is unique -/
theorem normal {s : ℝ} {ν : ℂ} (h : ‖ν‖ = 1) (H : ∀ y ∈ body g, inner ℝ ν (y - bd g s) ≤ 0) : ν = u s := by
  obtain ⟨α, rfl⟩ := exists_u h
  have a := H _ (hg.bd_mem α)
  rw [inner_ht, sub_eq_add_neg, ht_add, ht_neg, bd_ht] at a
  obtain ⟨n, hn⟩ := hg.eq_of s α (le_antisymm (hg.le s α) (by linarith))
  rw [hn, u, u, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-n, by push_cast; ring⟩
theorem normal' (s : ℝ) : ∀ y ∈ body g, inner ℝ (u s) (y - bd g s) ≤ 0 := fun y hy => by
  rw [inner_ht, sub_eq_add_neg, ht_add, ht_neg, bd_ht]; linarith [hy s]

/-- the next bounce point is unique -/
theorem next_unique {a x b b' : ℂ} (h : Bounce (body g) a x b) (h' : Bounce (body g) a x b') : b = b' := by
  obtain ⟨-, hx, hb, -, xb, ν, n1, N, e⟩ := bounce_def.mp h
  obtain ⟨-, -, hb', -, xb', ν', n1', N', e'⟩ := bounce_def.mp h'
  rw [hg.frontier_eq] at hx
  obtain ⟨s, rfl⟩ := hx
  rw [hg.normal n1 N] at e
  rw [hg.normal n1' N', ← e] at e'
  have key : ∀ b b' : ℂ, b ∈ frontier (body g) → b' ∈ frontier (body g) → bd g s ≠ b → bd g s ≠ b' → dir (bd g s) b' = dir (bd g s) b →
      ¬ ‖b - bd g s‖ < ‖b' - bd g s‖ := fun b b' hb hb' xb xb' e l => by
    have p : 0 < ‖b - bd g s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr xb.symm)
    have p' := p.trans l
    refine hb.2 (hg.strict.openSegment_subset (hg.bd_mem s) (closed.frontier_subset hb') xb' ?_)
    refine ⟨1 - ‖b - bd g s‖ / ‖b' - bd g s‖, ‖b - bd g s‖ / ‖b' - bd g s‖, sub_pos.mpr ((div_lt_one p').mpr l), by positivity, by ring, ?_⟩
    have : b - bd g s = ‖b - bd g s‖ • dir (bd g s) b' := by rw [e, dir_def, smul_smul, mul_inv_cancel₀ p.ne', one_smul]
    rw [dir_def, smul_smul, ← div_eq_mul_inv] at this
    rw [sub_smul, one_smul, sub_add_eq_add_sub, add_sub_assoc, ← smul_sub, ← this]; ring
  have E : ‖b - bd g s‖ = ‖b' - bd g s‖ :=
    le_antisymm (not_lt.mp (key b' b hb' hb xb' xb e'.symm)) (not_lt.mp (key b b' hb hb' xb xb' e'))
  have p : 0 < ‖b - bd g s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr xb.symm)
  rw [dir_def, dir_def, ← E] at e'
  have := smul_right_injective ℂ (inv_ne_zero p.ne') e'
  exact (sub_left_inj.mp this).symm

omit hg in
/-- a point on the right arc -/
theorem _root_.Treschev.arc_ne {g : ℝ → ℝ} {φ ψ : ℝ} (h1 : 0 < (bd g φ).re) (h2 : 0 < (bd g ψ).re) : 0 < (bd g φ + bd g ψ).re := by
  rw [add_re]; linarith

/-- **The reflection law** for a chord between the two arcs: a = γ(ψ₀), x = -γ(ψ₁), b = γ(ψ₂). The direction of the first chord is
-e^{it₀}, that of the second e^{it₁}, and the law is t₀ + t₁ = 2ψ₁. -/
theorem bounce_iff {ψ0 ψ1 ψ2 : ℝ} (h0 : 0 < (bd g ψ0).re) (h1 : 0 < (bd g ψ1).re) (h2 : 0 < (bd g ψ2).re) (hψ : |ψ1| < Real.pi / 2) :
    Bounce (body g) (bd g ψ0) (-bd g ψ1) (bd g ψ2) ↔ arg (bd g ψ0 + bd g ψ1) + arg (bd g ψ1 + bd g ψ2) = 2 * ψ1 := by
  have p0 := arc_ne h0 h1
  have p1 := arc_ne h1 h2
  have n0 : bd g ψ0 + bd g ψ1 ≠ 0 := fun h => by rw [h] at p0; simp at p0
  have n1 : bd g ψ1 + bd g ψ2 ≠ 0 := fun h => by rw [h] at p1; simp at p1
  have b0 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl p0)
  have b1 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl p1)
  have d0 : dir (bd g ψ0) (-bd g ψ1) = -u (arg (bd g ψ0 + bd g ψ1)) := by
    rw [← u_arg n0, dir_def, dir_def, show -bd g ψ1 - bd g ψ0 = -(bd g ψ0 + bd g ψ1) by ring, norm_neg, sub_zero, smul_neg]
  have d1 : dir (-bd g ψ1) (bd g ψ2) = u (arg (bd g ψ1 + bd g ψ2)) := by
    rw [← u_arg n1, dir_def, dir_def, show bd g ψ2 - -bd g ψ1 = bd g ψ1 + bd g ψ2 by ring, sub_zero]
  have nu : u (ψ1 + Real.pi) = -u ψ1 := by rw [u_add, u_pi]; ring
  have R : dir (bd g ψ0) (-bd g ψ1) - (2 * inner ℝ (u (ψ1 + Real.pi)) (dir (bd g ψ0) (-bd g ψ1))) • u (ψ1 + Real.pi) =
      u (2 * ψ1 - arg (bd g ψ0 + bd g ψ1)) := by
    have := refl_u (arg (bd g ψ0 + bd g ψ1)) ψ1
    rw [d0, nu, inner_neg_neg, smul_neg, sub_neg_eq_add]
    linear_combination -this
  have fr : ∀ ψ, bd g ψ ∈ frontier (body g) := fun ψ => by rw [hg.frontier_eq]; exact ⟨ψ, rfl⟩
  rw [bounce_def]
  constructor
  · rintro ⟨-, -, -, -, -, ν, hν, N, e⟩
    rw [← hg.bd_pi] at N
    rw [hg.normal hν N, R, d1] at e
    have := u_eq e (by
      rw [abs_lt] at *; constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, hψ.1, hψ.2])
    linarith
  · intro e
    refine ⟨fr _, by rw [← hg.bd_pi]; exact fr _, fr _, fun h => n0 (by rw [h]; ring), fun h => n1 (by rw [← h]; ring), u (ψ1 + Real.pi), u_norm _, ?_, ?_⟩
    · rw [← hg.bd_pi]; exact hg.normal' _
    · rw [R, d1]; congr 1; linarith

/-- the chord direction in terms of the generating function -/
theorem S_deriv2 (a b : ℝ) : HasDerivAt (fun y => S g a y)
    ((deriv g ((a + b) / 2) * Real.cos ((a - b) / 2) + g ((a + b) / 2) * Real.sin ((a - b) / 2)) / 2) b := by
  have h1 : HasDerivAt (fun y => (a + y) / 2) (1 / 2) b := ((hasDerivAt_id b).const_add a).div_const 2
  have h2 : HasDerivAt (fun y => (a - y) / 2) (-1 / 2) b := ((hasDerivAt_id b).const_sub a).div_const 2
  refine HasDerivAt.congr_deriv (((hg.d0 _).comp b h1).mul h2.cos) ?_
  simp only [Function.comp]; ring
theorem S_deriv1 (a b : ℝ) : HasDerivAt (fun x => S g x b)
    ((deriv g ((a + b) / 2) * Real.cos ((a - b) / 2) - g ((a + b) / 2) * Real.sin ((a - b) / 2)) / 2) a := by
  have h1 : HasDerivAt (fun y => (y + b) / 2) (1 / 2) a := ((hasDerivAt_id a).add_const b).div_const 2
  have h2 : HasDerivAt (fun y => (y - b) / 2) (1 / 2) a := ((hasDerivAt_id a).sub_const b).div_const 2
  refine HasDerivAt.congr_deriv (((hg.d0 _).comp a h1).mul h2.cos) ?_
  simp only [Function.comp]; ring
theorem chord_S (a b c : ℝ) : ((bd g ((a + b) / 2) + bd g ((b + c) / 2)) * u (-b)).im =
    2 * (deriv (fun y => S g a y) b + deriv (fun x => S g x c) b) := by
  rw [(hg.S_deriv2 a b).deriv, (hg.S_deriv1 b c).deriv]
  have e : ∀ ψ, (bd g ψ * u (-b)).im = g ψ * Real.sin (ψ - b) + deriv g ψ * Real.cos (ψ - b) := fun ψ => by
    rw [mul_im, bd_re, bd_im, u_re, u_im, Real.sin_neg, Real.cos_neg, Real.sin_sub, Real.cos_sub]; ring
  rw [add_mul, add_im, e, e, show (a + b) / 2 - b = (a - b) / 2 by ring, show (b + c) / 2 - b = -((b - c) / 2) by ring, Real.sin_neg, Real.cos_neg]
  ring
omit hg in
theorem _root_.Treschev.arg_iff {w : ℂ} (h : 0 < w.re) {t : ℝ} (ht : |t| < Real.pi / 2) : arg w = t ↔ (w * u (-t)).im = 0 := by
  have w0 : w ≠ 0 := fun e => by rw [e] at h; simp at h
  constructor
  · rintro rfl
    have := norm_mul_exp_arg_mul_I w
    have e : w * u (-arg w) = ‖w‖ := by
      calc w * u (-arg w) = ‖w‖ * cexp (arg w * I) * u (-arg w) := by rw [this]
        _ = ‖w‖ * (u (arg w) * u (-arg w)) := by rw [mul_assoc]; rfl
        _ = ‖w‖ := by rw [← u_add, add_neg_cancel]; simp [u]
    rw [e, ofReal_im]
  · intro e
    have c := Real.cos_pos_of_mem_Ioo (abs_lt.mp ht)
    set r := (w * u (-t)).re
    have hr : w * u (-t) = r := Complex.ext rfl (by rw [e, ofReal_im])
    have hw : w = r * u t := by rw [← hr, mul_assoc, ← u_add, neg_add_cancel]; simp [u]
    have : w.re = r * Real.cos t := by conv_lhs => rw [hw]
                                       rw [re_ofReal_mul, u_re]
    have r0 : 0 < r := by by_contra! l; nlinarith
    rw [hw, u, arg_ofReal_mul r0, exp_mul_I, arg_cos_add_sin_mul_I]
    rw [abs_lt] at ht; constructor <;> linarith [Real.pi_pos, ht.1, ht.2]

omit hg in
theorem _root_.Treschev.Bounce.neg {Ω : Set ℂ} (hΩ : ∀ x ∈ Ω, -x ∈ Ω) {a x b : ℂ} (h : Bounce Ω a x b) : Bounce Ω (-a) (-x) (-b) := by
  have e : Neg.neg ⁻¹' Ω = Ω := Subset.antisymm (fun x hx => by simpa using hΩ _ hx) fun x hx => hΩ x hx
  have fr : ∀ x ∈ frontier Ω, -x ∈ frontier Ω := fun x hx => by
    have : frontier (Neg.neg ⁻¹' Ω) = Neg.neg ⁻¹' frontier Ω := ((Homeomorph.neg ℂ).preimage_frontier Ω).symm
    rw [e] at this
    rw [this] at hx; exact hx
  have d : ∀ p q : ℂ, dir (-p) (-q) = -dir p q := fun p q => by
    rw [dir_def, dir_def, show -q - -p = -(q - p) by ring, norm_neg, smul_neg]
  obtain ⟨h1, h2, h3, h4, h5, ν, n, N, E⟩ := bounce_def.mp h
  refine bounce_def.mpr ⟨fr _ h1, fr _ h2, fr _ h3, fun h => h4 (neg_injective h), fun h => h5 (neg_injective h), -ν, by rwa [norm_neg], fun y hy => ?_, ?_⟩
  · have := N _ (hΩ y hy)
    rw [inner_neg_left, ← inner_neg_right, show -(y - -x) = -y - x by ring]; exact this
  · rw [d, d, E, inner_neg_neg, smul_neg]; abel

/-- **Derivation of (1.2).** Let x_n = (-1)^n γ(ψ_n), where the points γ(ψ_n) lie on the right arc. These are the bounce points of a billiard trajectory
iff ψ_n = (t_{n-1}+t_n)/2 and ∂₂S(t_{n-1},t_n) + ∂₁S(t_n,t_{n+1}) = 0 for a sequence t_n ∈ (-π/2,π/2). Here t_n is the angle of the
line x_n x_{n+1}: x_{n+1} - x_n = (-1)^(n+1) (γ(ψ_n) + γ(ψ_{n+1})), and t_n is the argument of γ(ψ_n) + γ(ψ_{n+1}). -/
theorem trajectory_iff {ψ : ℤ → ℝ} (h : ∀ n, 0 < (bd g (ψ n)).re) (hψ : ∀ n, |ψ n| < Real.pi / 2) :
    (∀ n : ℤ, Bounce (body g) ((-1) ^ (n - 1) * bd g (ψ (n - 1))) ((-1) ^ n * bd g (ψ n)) ((-1) ^ (n + 1) * bd g (ψ (n + 1)))) ↔
    ∃ t : ℤ → ℝ, (∀ n, t n = arg (bd g (ψ n) + bd g (ψ (n + 1)))) ∧ (∀ n, |t n| < Real.pi / 2) ∧ (∀ n, ψ n = (t (n - 1) + t n) / 2) ∧
      ∀ n, deriv (fun y => S g (t (n - 1)) y) (t n) + deriv (fun x => S g x (t (n + 1))) (t n) = 0 := by
  have hN : ∀ x ∈ body g, -x ∈ body g := fun x hx => hg.neg_mem hx
  have step : ∀ n : ℤ, Bounce (body g) ((-1) ^ (n - 1) * bd g (ψ (n - 1))) ((-1) ^ n * bd g (ψ n)) ((-1) ^ (n + 1) * bd g (ψ (n + 1))) ↔
      arg (bd g (ψ (n - 1)) + bd g (ψ n)) + arg (bd g (ψ n) + bd g (ψ (n + 1))) = 2 * ψ n := fun n => by
    rw [← hg.bounce_iff (h _) (h _) (h _) (hψ n)]
    have m : (-1 : ℂ) ≠ 0 := by norm_num
    rcases Int.even_or_odd n with e | e
    · rw [zpow_sub_one₀ m, zpow_add_one₀ m, e.neg_one_zpow]; norm_num
      constructor <;> intro H <;> simpa using H.neg hN
    · rw [zpow_sub_one₀ m, zpow_add_one₀ m, e.neg_one_zpow]; norm_num
  simp only [step]
  constructor
  · intro H
    set t : ℤ → ℝ := fun n => arg (bd g (ψ n) + bd g (ψ (n + 1))) with ht
    have tb : ∀ n, |t n| < Real.pi / 2 := fun n => abs_arg_lt_pi_div_two_iff.mpr (Or.inl (arc_ne (h _) (h _)))
    have e : ∀ n, ψ n = (t (n - 1) + t n) / 2 := fun n => by
      have := H n; simp only [ht, sub_add_cancel]; linarith
    refine ⟨t, fun _ => rfl, tb, e, fun n => ?_⟩
    have := (arg_iff (arc_ne (h n) (h (n + 1))) (tb n)).mp rfl
    have e' := e (n + 1); rw [add_sub_cancel_right] at e'
    rw [e', e n, hg.chord_S] at this
    linarith
  · rintro ⟨t, -, tb, e, E⟩ n
    have A : ∀ n, arg (bd g (ψ n) + bd g (ψ (n + 1))) = t n := fun n => by
      refine (arg_iff (arc_ne (h _) (h _)) (tb n)).mpr ?_
      have e' := e (n + 1); rw [add_sub_cancel_right] at e'
      rw [e', e n, hg.chord_S, E n, mul_zero]
    have := A (n - 1); rw [sub_add_cancel] at this
    rw [this, A n, e n]; ring
end Supp
end Treschev
