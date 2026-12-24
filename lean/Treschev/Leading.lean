import Treschev.Angle
set_option linter.deprecated false

/-! Leading-order analysis of E(q,φ): the degree-n part of E(q+Δq,φ+u) - E(q,φ). -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

theorem comp_low {c : PowerSeries ℂ} {N : ℕ} (hc : ∀ i < N, coeff i c = 0) {G : DS} (hG : Ord 1 G) : Ord N (comp c G) :=
  fun p hp => by
    rw [cf_comp hG]
    refine sum_eq_zero fun i hi => ?_
    rw [hc i (by have := mem_range.mp hi; omega), zero_mul]

theorem lead_mul {n : ℕ} {u : DS} (hu : Ord n u) (A : DS) {p : ℕ × ℕ} (hp : p.1 + p.2 = n) :
    cf (A * u) p = cf A (0, 0) * cf u p := by
  have o : Ord 1 (A - K (cf A (0, 0))) := fun r hr => by
    have : r = (0, 0) := Prod.ext (by simp only; omega) (by simp only; omega)
    rw [this, cf_sub, cf_K, if_pos rfl, sub_self]
  have := (o.mul hu) p (by omega)
  rw [sub_mul, cf_sub, sub_eq_zero, cf_K_mul] at this
  exact this

theorem cf00_mul (A B : DS) : cf (A * B) (0, 0) = cf A (0, 0) * cf B (0, 0) := lead_mul (Ord.zero B) A rfl
theorem cf00_comp {G : DS} (hG : Ord 1 G) (c : PowerSeries ℂ) : cf (comp c G) (0, 0) = coeff 0 c := by
  rw [cf_comp hG]; simp [cf_one]

theorem lin_quad {c : PowerSeries ℂ} {G η : DS} {n : ℕ} (hn : 1 ≤ n) (hG : Ord 1 G) (hη : Ord n η) :
    Ord (n + 1) (comp c (G + η) - comp c G - comp (dd c) G * η) := by
  have h1 : Ord 1 η := hη.mono hn
  have t := (taylor hG h1 c (n + 1 + 2)).mono (show n + 1 ≤ n + 1 + 2 by omega)
  rw [sum_range_succ', sum_range_succ', show tay c G η 0 = comp c G by simp [tay, K_one],
    show tay c G η (0 + 1) = comp (dd c) G * η by simp [tay, K_one]] at t
  have o : Ord (n + 1) (∑ k ∈ range (n + 1), tay c G η (k + 1 + 1)) := Ord.sum _ _ fun k _ => by
    rw [tay, show η ^ (k + 1 + 1) = (η * η) * η ^ k by ring]
    exact (((hη.mul hη).mono (by omega)).mulr _).mull _
  have := t.add o
  convert this using 1; ring

theorem prod_quad {n : ℕ} (hn : 1 ≤ n) {x x' x1 y y' y1 : DS} (dx : Ord n (x' - x)) (dy : Ord n (y' - y))
    (rx : Ord (n + 1) (x' - x - x1)) (ry : Ord (n + 1) (y' - y - y1)) :
    Ord (n + 1) (x' * y' - x * y - x1 * y - x * y1) := by
  have e : x' * y' - x * y - x1 * y - x * y1 = (x' - x) * (y' - y) + (x' - x - x1) * y + x * (y' - y - y1) := by ring
  rw [e]
  exact (((dx.mul dy).mono (by omega)).add (rx.mulr _)).add (ry.mull _)

variable {κ μ : ℂ} {q : PowerSeries ℂ} {φ u : DS}

theorem E_lin (μ0 : μ ≠ 0) {n : ℕ} (hn : 1 ≤ n) (hφ : Ord 1 φ) (hu : Ord n u) :
    Ord (n + 1) (EE κ μ q (φ + u) - EE κ μ q φ - Lop (μ * μ) (hh κ μ q φ) (BB κ μ q φ) u) := by
  have hu1 : Ord 1 u := hu.mono hn
  have oα : Ord n (mm κ μ u) := ((hu.mult _).add (hu.mult _)).K _
  have oβ : Ord n (dm μ u) := ((hu.mult _).sub (hu.mult _)).K _
  have om := mm_ord (κ := κ) (μ := μ) hφ
  have od := dm_ord (μ := μ) hφ
  have a1 := comp_incr_ord (c := q) om (mm_ord hu1) oα
  have b1 := comp_incr_ord (c := dd q) om (mm_ord hu1) oα
  have c1 := comp_incr_ord (c := cosc) od (dm_ord hu1) oβ
  have d1 := comp_incr_ord (c := sinc) od (dm_ord hu1) oβ
  have p1 := (prod_quad hn b1 c1 (lin_quad hn om oα) (lin_quad hn od oβ)).mull (kk κ)
  have p2 := (prod_quad hn a1 d1 (lin_quad hn om oα) (lin_quad hn od oβ)).mull ll
  have cn : comp (dd cosc) (dm μ φ) = -comp sinc (dm μ φ) := by
    rw [dd_cos]; exact comp_negl (dm_ord hφ) _
  have na := p1.sub p2
  have nb := p1.add p2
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
  exact (na.mult _).add (nb.mult _)

/-- κ²q''(0)/4 -/
noncomputable def Aq (κ : ℂ) (q : PowerSeries ℂ) : ℂ := κ ^ 2 / 2 * coeff 2 q
/-- multiplier of the linearisation at the origin on the mode s = j-k -/
noncomputable def mlt (κ lam : ℂ) (q : PowerSeries ℂ) (s : ℤ) : ℂ :=
  2 * (Aq κ q - coeff 0 q / 4) + (Aq κ q + coeff 0 q / 4) * (lam ^ s + lam⁻¹ ^ s)

theorem coeff0_dd2 (q : PowerSeries ℂ) : coeff 0 (dd (dd q)) = 2 * coeff 2 q := by
  rw [coeff_dd, coeff_dd]; push_cast; ring
theorem C00 (hφ : Ord 1 φ) : cf (CC μ φ) (0, 0) = 1 := by rw [CC, cf00_comp (dm_ord hφ), coeff_cosc]; simp
theorem S00 (hφ : Ord 1 φ) : cf (SS μ φ) (0, 0) = 0 := by rw [SS, cf00_comp (dm_ord hφ), coeff_sinc]; simp
theorem k00 : cf (kk κ) (0, 0) = κ / 2 := by rw [kk, cf_K, if_pos rfl]
theorem l00 : cf ll (0, 0) = 1 / 2 := by rw [ll, cf_K, if_pos rfl]
theorem h00_eq (hφ : Ord 1 φ) : cf (hh κ μ q φ) (0, 0) = Aq κ q + coeff 0 q / 4 := by
  rw [hh, diag_rot, Hab, cf_add]; simp only [cf00_mul, C00 hφ, k00, l00, QQ, cf00_comp (mm_ord hφ), coeff0_dd2, Aq]; ring
theorem B00_eq (hφ : Ord 1 φ) : cf (BB κ μ q φ) (0, 0) = 2 * (Aq κ q - coeff 0 q / 4) := by
  rw [BB, cf_add, diag_rot, diag_rot, Haa, Hbb, cf_sub, cf_sub, cf_sub, cf_add]
  simp only [cf00_mul, C00 hφ, S00 hφ, k00, l00, QQ, cf00_comp (mm_ord hφ), coeff0_dd2, Aq]; ring

theorem Lop_lead (hφ : Ord 1 φ) {n : ℕ} (hu : Ord n u) {p : ℕ × ℕ} (hp : p.1 + p.2 = n) :
    cf (Lop (μ * μ) (hh κ μ q φ) (BB κ μ q φ) u) p = mlt κ (μ * μ) q ((p.1 : ℤ) - p.2) * cf u p := by
  have hr : ∀ ν : ℂ, Ord n (rot ν u) := fun ν => hu.mult _
  rw [Lop, cf_add, cf_add, lead_mul (hr _) _ hp, lead_mul hu _ hp, lead_mul (hr _) _ hp, diag_rot, h00_eq hφ, B00_eq hφ,
    cf_rot, cf_rot, mlt]
  ring

/-! ### Binomial coefficients of m^n -/
theorem cf_lin_pow (n : ℕ) : ∀ p : ℕ × ℕ, cf ((zz + ww) ^ n) p = if p.1 + p.2 = n then (n.choose p.1 : ℂ) else 0 := by
  induction n with
  | zero =>
    rintro ⟨a, b⟩
    rw [pow_zero, cf_one]
    by_cases h : a = 0 <;> by_cases h' : b = 0 <;> simp [h, h']
  | succ n ih =>
    rintro ⟨a, b⟩
    rw [pow_succ', add_mul, cf_add]
    rcases a with _ | a <;> rcases b with _ | b
    · rw [cf_X_mul0, cf_ww_mul0]; simp
    · rw [cf_X_mul0, cf_ww_mul, ih]; simp only
      by_cases h : 0 + b = n
      · rw [if_pos h, if_pos (by omega)]; simp
      · rw [if_neg h, if_neg (by omega)]; simp
    · rw [cf_X_mul, cf_ww_mul0, ih]; simp only
      by_cases h : a + 0 = n
      · rw [if_pos h, if_pos (by omega)]
        have : a = n := by omega
        subst this; simp
      · rw [if_neg h, if_neg (by omega)]; simp
    · rw [cf_X_mul, cf_ww_mul, ih, ih]; simp only
      by_cases h : a + 1 + (b + 1) = n + 1
      · rw [if_pos (show a + (b + 1) = n by omega), if_pos (show a + 1 + b = n by omega), if_pos h, Nat.choose_succ_succ]
        push_cast; ring
      · rw [if_neg (show ¬ a + (b + 1) = n by omega), if_neg (show ¬ a + 1 + b = n by omega), if_neg h, add_zero]

/-- φ = z + w + O₂ -/
structure Nrm (φ : DS) : Prop where
  o : Ord 1 φ
  a : cf φ (1, 0) = 1
  b : cf φ (0, 1) = 1

theorem Nrm.sub_lin (h : Nrm φ) : Ord 2 (φ - (zz + ww)) := by
  have l := cf_lin_pow 1
  rw [pow_one] at l
  rintro ⟨a, b⟩ hp
  rw [cf_sub, l]; simp only at hp ⊢
  have : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [h.o (0, 0) (by simp)]; simp
  · rw [h.a]; simp
  · rw [h.b]; simp

theorem mm_pow_lead (hκ : κ * (μ + μ⁻¹) = 1) (h : Nrm φ) (n : ℕ) {p : ℕ × ℕ} (hp : p.1 + p.2 = n) :
    cf (mm κ μ φ ^ n) p = (n.choose p.1 : ℂ) / 2 ^ n := by
  have ol : Ord 1 (zz + ww) := fun r hr => by
    have := cf_lin_pow 1 r; rw [pow_one] at this; rw [this, if_neg (by omega)]
  have e1 : mm κ μ (zz + ww) = K (1 / 2) * (zz + ww) := by
    have l := cf_lin_pow 1
    rw [pow_one] at l
    refine ext_cf ?_
    rintro ⟨a, b⟩
    rw [mm, kk, cf_K_mul, cf_K_mul, cf_add, cf_rot, cf_rot, l]; simp only
    split_ifs with hh
    · have : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp; linear_combination hκ / 2
      · simp; linear_combination hκ / 2
    · simp
  have o2 : Ord 2 (mm κ μ φ - K (1 / 2) * (zz + ww)) := by
    have e : mm κ μ φ - K (1 / 2) * (zz + ww) = mm κ μ (φ - (zz + ww)) := by
      rw [← e1]; have := mm_add (κ := κ) (μ := μ) (φ := φ - (zz + ww)) (u := zz + ww)
      rw [sub_add_cancel] at this; rw [this]; ring
    rw [e]; exact ((h.sub_lin.mult _).add (h.sub_lin.mult _)).K _
  have key : cf (mm κ μ φ ^ n) p = cf ((K (1 / 2) * (zz + ww)) ^ n) p := by
    rcases n with _ | n
    · simp
    · have := Ord.pow_sub (mm_ord h.o) (ol.K _) o2 n p (by omega)
      rwa [cf_sub, sub_eq_zero] at this
  have kp0 : ∀ (c : ℂ) n, K c ^ n = K (c ^ n) := fun c n => by rw [K, K, map_pow]
  have kp := kp0 (1 / 2)
  rw [key, mul_pow, kp, cf_K_mul, cf_lin_pow, if_pos hp]
  rw [one_div, inv_pow]; field_simp

theorem E_dq_lead (hκ : κ * (μ + μ⁻¹) = 1) (h : Nrm φ) {dq : PowerSeries ℂ} {n : ℕ} (hd : ∀ i < n + 1, coeff i dq = 0)
    {p : ℕ × ℕ} (hp : p.1 + p.2 = n) :
    cf (EE κ μ dq φ) p = κ / 2 * (μ ^ ((p.1 : ℤ) - p.2) + μ⁻¹ ^ ((p.1 : ℤ) - p.2)) *
      (coeff (n + 1) dq * ((n : ℂ) + 1)) * ((n.choose p.1 : ℂ) / 2 ^ n) := by
  have o0 : Ord (n + 1) (QQ κ μ φ dq) := comp_low hd (mm_ord h.o)
  have o1 : Ord n (QQ κ μ φ (dd dq)) := comp_low (fun i hi => by rw [coeff_dd, hd _ (by omega), zero_mul]) (mm_ord h.o)
  have c1 : cf (QQ κ μ φ (dd dq)) p = coeff (n + 1) dq * ((n : ℂ) + 1) * ((n.choose p.1 : ℂ) / 2 ^ n) := by
    rw [QQ, cf_comp (mm_ord h.o), sum_eq_single n (fun i hi hne => by
      have := mem_range.mp hi; rw [coeff_dd, hd _ (by omega), zero_mul, zero_mul]) (fun hh => absurd (mem_range.mpr (by omega)) hh),
      coeff_dd, mm_pow_lead hκ h n hp]
  have a1 : cf (kk κ * QQ κ μ φ (dd dq) * CC μ φ) p = κ / 2 * cf (QQ κ μ φ (dd dq)) p := by
    rw [mul_comm, lead_mul (o1.mull _) _ hp, C00 h.o, one_mul, lead_mul o1 _ hp, k00]
  have a2 : cf (ll * QQ κ μ φ dq * SS μ φ) p = 0 := ((o0.mull _).mulr _) p (by omega)
  rw [EE, cf_add, cf_rot, cf_rot, Ya, Yb, cf_sub, cf_add, a1, a2, c1]; ring

/-- **Leading order.** -/
theorem lead_all (μ0 : μ ≠ 0) (hκ : κ * (μ + μ⁻¹) = 1) {n : ℕ} (hn : 1 ≤ n) {dq : PowerSeries ℂ} (hφ : Ord 1 φ) (h' : Nrm (φ + u))
    (hu : Ord n u) (hd : ∀ i < n + 1, coeff i dq = 0) {p : ℕ × ℕ} (hp : p.1 + p.2 = n) :
    cf (EE κ μ (q + dq) (φ + u)) p = cf (EE κ μ q φ) p + mlt κ (μ * μ) q ((p.1 : ℤ) - p.2) * cf u p +
      κ / 2 * (μ ^ ((p.1 : ℤ) - p.2) + μ⁻¹ ^ ((p.1 : ℤ) - p.2)) *
      (coeff (n + 1) dq * ((n : ℂ) + 1)) * ((n.choose p.1 : ℂ) / 2 ^ n) := by
  have a := E_lin (κ := κ) (q := q) μ0 hn hφ hu p (by omega)
  rw [cf_sub, cf_sub, Lop_lead hφ hu hp] at a
  rw [EE_add_q h'.o, cf_add, E_dq_lead hκ h' hd hp]
  linear_combination a

theorem EE_zero (hq : coeff 1 q = 0) : EE κ μ q 0 = 0 := by
  have r0 : ∀ ν, rot ν (0 : DS) = 0 := fun ν => ext_cf fun p => by simp
  have c0 : ∀ c : PowerSeries ℂ, comp c (0 : DS) = K (coeff 0 c) := fun c => by
    refine (comp_uniq (fun p _ => by simp) c fun D => ?_).symm
    rcases D with _ | D
    · exact Ord.zero _
    · rw [part, sum_eq_single 0 (fun i _ hi => by rw [zero_pow hi, mul_zero]) (by simp), pow_zero, mul_one, sub_self]
      intro p _; simp
  have m0 : mm κ μ 0 = 0 := by rw [mm, r0, r0]; ring
  have d0 : dm μ 0 = 0 := by rw [dm, r0, r0]; ring
  have k0 : K (0 : ℂ) = 0 := by simp [K]
  have s0 : SS μ 0 = 0 := by rw [SS, d0, c0, coeff_sinc]; simp [k0]
  have q1 : QQ κ μ 0 (dd q) = 0 := by rw [QQ, m0, c0, coeff_dd, zero_add, hq, zero_mul, k0]
  rw [EE, Ya, Yb, s0, q1]
  simp only [mul_zero, zero_mul, sub_zero, add_zero, r0]

/-- The degree-one part of E is the multiplier at s = 1. -/
theorem E_deg1 (μ0 : μ ≠ 0) (hκ : κ * (μ + μ⁻¹) = 1) (hq : coeff 1 q = 0) (h : Nrm φ) {p : ℕ × ℕ} (hp : p.1 + p.2 = 1) :
    cf (EE κ μ q φ) p = mlt κ (μ * μ) q ((p.1 : ℤ) - p.2) * cf φ p := by
  have := lead_all (κ := κ) (q := q) (φ := 0) (u := φ) (dq := 0) μ0 hκ le_rfl (fun p _ => by simp) (by rw [zero_add]; exact h) h.o
    (fun i _ => by simp) hp
  rw [add_zero, zero_add, EE_zero hq] at this
  rw [this]; simp

theorem mlt_neg (lam : ℂ) (s : ℤ) : mlt κ lam q (-s) = mlt κ lam q s := by
  rw [mlt, mlt, inv_zpow', inv_zpow', neg_neg]; ring

/-- Non-resonance. -/
theorem mlt_ne {lam : ℂ} {γ τ : ℝ} (hγ : 0 < γ) (hd : Dio lam γ τ) (l0 : lam ≠ 0) (hq : coeff 0 q = 1) (h1 : mlt κ lam q 1 = 0)
    {s : ℤ} (s1 : s ≠ 1) (s2 : s ≠ -1) : mlt κ lam q s ≠ 0 := by
  have ne1 : ∀ t : ℤ, t ≠ 0 → lam ^ t ≠ 1 := fun t ht h => by
    have := hd t ht
    rw [h, sub_self, norm_zero] at this
    have q : (0 : ℝ) < |(t : ℝ)| := abs_pos.mpr (by exact_mod_cast ht)
    have : 0 < γ * |(t : ℝ)| ^ (-τ) := by positivity
    linarith
  intro h
  rw [mlt, hq] at h h1
  have hA : Aq κ q + 1 / 4 ≠ 0 := fun hh => by
    rw [hh, zero_mul, add_zero] at h1
    have : (1 : ℂ) = 0 := by linear_combination 2 * hh - h1
    exact one_ne_zero this
  have e : (Aq κ q + 1 / 4) * ((lam ^ s + lam⁻¹ ^ s) - (lam ^ (1 : ℤ) + lam⁻¹ ^ (1 : ℤ))) = 0 := by linear_combination h - h1
  have e2 := (mul_eq_zero.mp e).resolve_left hA
  have li : lam ^ s * lam⁻¹ ^ s = 1 := by rw [← mul_zpow, mul_inv_cancel₀ l0, one_zpow]
  rw [zpow_one, zpow_one] at e2
  have e3 : (lam ^ s - lam) * (lam ^ s - lam⁻¹) = 0 := by
    linear_combination lam ^ s * e2 - li + mul_inv_cancel₀ l0
  rcases mul_eq_zero.mp e3 with h' | h'
  · apply ne1 (s - 1) (by omega)
    rw [zpow_sub₀ l0, zpow_one, sub_eq_zero.mp h', div_self l0]
  · apply ne1 (s + 1) (by omega)
    rw [zpow_add₀ l0, zpow_one, sub_eq_zero.mp h', inv_mul_cancel₀ l0]

/-- The multiplier of Lemma 5.1: Θ(s) = h₀(λ^s + λ^{-s} - λ - λ⁻¹), h₀ = κ². -/
theorem mlt_theta {κ μ : ℂ} (μ0 : μ ≠ 0) (hκ : κ * (μ + μ⁻¹) = 1) {q : PowerSeries ℂ} (hq : coeff 0 q = 1)
    (h1 : mlt κ (μ * μ) q 1 = 0) (s : ℤ) :
    mlt κ (μ * μ) q s = κ ^ 2 * ((μ * μ) ^ s + (μ * μ) ^ (-s) - μ * μ - (μ * μ)⁻¹) := by
  rw [mlt, hq, zpow_one, zpow_one] at h1
  have e : (μ * μ)⁻¹ = μ⁻¹ * μ⁻¹ := mul_inv _ _
  have m := mul_inv_cancel₀ μ0
  have hA : Aq κ q + 1 / 4 = κ ^ 2 := by
    rw [e] at h1
    linear_combination κ ^ 2 * h1 - (Aq κ q + 1 / 4) * (κ * (μ + μ⁻¹) + 1) * hκ + 2 * κ ^ 2 * (Aq κ q + 1 / 4) * m
  rw [mlt, hq, inv_zpow', ← hA]; linear_combination h1

/-- **Lemma 5.1**, as in the text: the degree-n part of E(q+Δq,χ+u) - E(q,χ). -/
theorem lead_theta {κ μ : ℂ} {q : PowerSeries ℂ} {φ u : DS} (μ0 : μ ≠ 0) (hκ : κ * (μ + μ⁻¹) = 1) (hq : coeff 0 q = 1)
    (h1 : mlt κ (μ * μ) q 1 = 0) {n : ℕ} (hn : 1 ≤ n) {dq : PowerSeries ℂ} (hφ : Ord 1 φ) (h' : Nrm (φ + u))
    (hu : Ord n u) (hd : ∀ i < n + 1, coeff i dq = 0) {p : ℕ × ℕ} (hp : p.1 + p.2 = n) :
    cf (EE κ μ (q + dq) (φ + u)) p = cf (EE κ μ q φ) p +
      κ ^ 2 * ((μ * μ) ^ ((p.1 : ℤ) - p.2) + (μ * μ) ^ (-((p.1 : ℤ) - p.2)) - μ * μ - (μ * μ)⁻¹) * cf u p +
      κ / 2 * (μ ^ ((p.1 : ℤ) - p.2) + μ⁻¹ ^ ((p.1 : ℤ) - p.2)) *
      (coeff (n + 1) dq * ((n : ℂ) + 1)) * ((n.choose p.1 : ℂ) / 2 ^ n) := by
  rw [lead_all μ0 hκ hn hφ h' hu hd hp, mlt_theta μ0 hκ hq h1]

end Treschev
