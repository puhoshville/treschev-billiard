import Treschev.Table.Graph
import Treschev.Table.Coeff
set_option linter.deprecated false

/-! # Treschev's equation and the equation of Theorem 1.2 (Section 1.3)

The boundary near the orbit consists of the graphs of F (below) and -F (above), F(0) < 0. The bounce points alternate between them, and
the chord between the points with abscissas x, y has length √((x-y)² + (F(x)+F(y))²). -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-! ### Definitions -/
/-- the squared length of the chord between (x, F(x)) and (y, -F(y)) -/
noncomputable def chordSq (F : PowerSeries ℂ) (x y : DS) : DS := (x - y) ^ 2 + (comp F x + comp F y) ^ 2
/-- L ∂L/∂x for the length L of this chord, see `hasDerivAt_chord` -/
noncomputable def force (F : PowerSeries ℂ) (x y : DS) : DS := x - y + comp (dd F) x * (comp F x + comp F y)

/-- A formal solution in Treschev's setting: F is even, F(0) = f₀, χ is odd, χ = az + bw + O₃. With χ⁺ = χ(λz, λ⁻¹w) and
χ⁻ = χ(λ⁻¹z, λw) the equation is ∂₂L(χ⁻,χ) + ∂₁L(χ,χ⁺) = 0, multiplied by the two lengths. Here l = L(χ,χ⁺) is the root
with l(0) = -2f₀, and L(χ⁻,χ) = l(λ⁻¹z, λw). No reality or convergence is assumed. -/
structure GraphSol (lam : ℂ) (f₀ : ℝ) (a b : ℂ) (F : PowerSeries ℂ) (χ : DS) : Prop where
  even : ∀ i, Odd i → coeff i F = 0
  value : coeff 0 F = f₀
  odd : ∀ p : ℕ × ℕ, Even (p.1 + p.2) → cf χ p = 0
  lin1 : cf χ (1, 0) = a
  lin2 : cf χ (0, 1) = b
  conj : ∃ l : DS, l ^ 2 = chordSq F χ (rot lam χ) ∧ cf l (0, 0) = ((-2 * f₀ : ℝ) : ℂ) ∧
    force F χ (rot lam⁻¹ χ) * l + force F χ (rot lam χ) * rot lam⁻¹ l = 0

/-- `force` is L ∂L/∂x for the actual length L of the chord between (x, F(x)) and (y, -F(y)). -/
theorem hasDerivAt_chord (F : ℝ → ℝ) (x y F' : ℝ) (hF : HasDerivAt F F' x) (h : 0 < (x - y) ^ 2 + (F x + F y) ^ 2) :
    HasDerivAt (fun t => √((t - y) ^ 2 + (F t + F y) ^ 2)) ((x - y + F' * (F x + F y)) / √((x - y) ^ 2 + (F x + F y) ^ 2)) x := by
  have s := ((((hasDerivAt_id x).sub_const y).fun_pow 2).add ((hF.add_const (F y)).fun_pow 2)).sqrt (by simpa using h.ne')
  refine s.congr_deriv ?_
  have : √((x - y) ^ 2 + (F x + F y) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  simp only [id, Pi.add_apply]
  field_simp; push_cast; ring

/-! ### Double series -/
theorem ds_inv {G : DS} (h : cf G (0, 0) ≠ 0) : ∃ I : DS, G * I = 1 := by
  have u : IsUnit G := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, ← cf_const]; exact isUnit_iff_ne_zero.mpr h
  exact u.exists_right_inv
theorem ne0 {G : DS} (h : cf G (0, 0) ≠ 0) : G ≠ 0 := fun e => h (by rw [e]; simp [cf])
theorem cf00_K (c : ℂ) : cf (K c) (0, 0) = c := by rw [cf_K, if_pos rfl]
theorem cf00_rot (ν : ℂ) (G : DS) : cf (rot ν G) (0, 0) = cf G (0, 0) := by rw [cf_rot]; simp
theorem ord1_iff {G : DS} : Ord 1 G ↔ cf G (0, 0) = 0 := by
  constructor
  · intro h; exact h _ (by norm_num)
  · intro h p hp; rw [show p = (0, 0) from Prod.ext (by simp only; omega) (by simp only; omega)]; exact h
theorem comp_sub (a b : PowerSeries ℂ) {G : DS} (o : Ord 1 G) : comp (a - b) G = comp a G - comp b G := by
  rw [sub_eq_add_neg, comp_add o, comp_negl o, sub_eq_add_neg]
theorem chord_unique {l l' : DS} (h0 : cf l (0, 0) ≠ 0) (h : l ^ 2 = l' ^ 2) (e : cf l' (0, 0) = cf l (0, 0)) : l = l' := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact h
  · exfalso
    have := congrArg (fun G => cf G (0, 0)) h
    simp only [cf_neg, e] at this
    exact h0 (self_eq_neg.mp this)

theorem cf_ww (p : ℕ × ℕ) : cf ww p = if p = (0, 1) then 1 else 0 := by have := cf_mono 0 1 p; rwa [pow_one, pow_zero, one_mul] at this
theorem cf_XX (p : ℕ × ℕ) : cf zz p = if p = (1, 0) then 1 else 0 := by have := cf_mono 1 0 p; rwa [pow_one, pow_zero, mul_one] at this
theorem ord_ww : Ord 1 ww := ord1_iff.mpr (by rw [cf_ww]; simp)
theorem cf_comp_ww (c : PowerSeries ℂ) (p : ℕ × ℕ) : cf (comp c ww) p = if p.1 = 0 then coeff p.2 c else 0 := by
  have h : ∀ i, cf (ww ^ i) p = if p = (0, i) then 1 else 0 := fun i => by have := cf_mono 0 i p; rwa [pow_zero, one_mul] at this
  rw [cf_comp ord_ww]; simp only [h]
  rcases p with ⟨a, b⟩
  simp only [Prod.mk.injEq]
  split_ifs with ha
  · rw [sum_eq_single b (fun i _ hi => by rw [if_neg (by rintro ⟨_, h⟩; exact hi h.symm), mul_zero])
      (fun hh => absurd (mem_range.mpr (by omega)) hh)]
    simp [ha]
  · exact sum_eq_zero fun i _ => by rw [if_neg (by rintro ⟨h, _⟩; exact ha h), mul_zero]
/-- c(z) d(w) -/
theorem cf_prod (c d : PowerSeries ℂ) (p : ℕ × ℕ) : cf (comp c zz * comp d ww) p = coeff p.1 c * coeff p.2 d := by
  rw [cf_mul, sum_eq_single (p.1, 0), sum_eq_single (0, p.2)]
  · simp only [← emb_comp, cf_emb, cf_comp_ww, if_true]
  · intro b hb h
    rw [HasAntidiagonal.mem_antidiagonal] at hb
    rw [← emb_comp, cf_emb, if_neg, zero_mul]
    intro h0; exact h (Prod.ext h0 (by simp only at h0 ⊢; omega))
  · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h
  · intro a ha h
    rw [HasAntidiagonal.mem_antidiagonal] at ha
    refine sum_eq_zero fun b _ => ?_
    rw [cf_comp_ww, if_neg, mul_zero]
    intro h0; exact h (Prod.ext (by simp only at h0 ⊢; omega) h0)
  · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h
theorem cf_comp_sum (c : PowerSeries ℂ) (p : ℕ × ℕ) : cf (comp c (zz + ww)) p = coeff (p.1 + p.2) c * ((p.1 + p.2).choose p.1 : ℂ) := by
  rw [cf_comp (ord_X.add ord_ww)]; simp only [cf_lin_pow]
  rw [sum_eq_single (p.1 + p.2) (fun i _ hi => by rw [if_neg (Ne.symm hi), mul_zero]) (fun hh => absurd (mem_range.mpr (by omega)) hh), if_pos rfl]
theorem choose_fac (a b : ℕ) : ((a + b).choose a : ℂ) / ((a + b).factorial : ℂ) = 1 / (a.factorial * b.factorial) := by
  have h : ((a + b).choose a : ℂ) * a.factorial * b.factorial = (a + b).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at this; exact_mod_cast this
  have h1 : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  have h2 : (b.factorial : ℂ) ≠ 0 := by exact_mod_cast b.factorial_ne_zero
  have h3 : ((a + b).factorial : ℂ) ≠ 0 := by exact_mod_cast (a + b).factorial_ne_zero
  rw [div_eq_div_iff h3 (mul_ne_zero h1 h2)]; linear_combination h
theorem sin_add0 : comp sinc (zz + ww) = comp sinc zz * comp cosc ww + comp cosc zz * comp sinc ww := ext_cf fun p => by
  rw [cf_add, cf_prod, cf_prod, cf_comp_sum]; simp only [coeff_sinc, coeff_cosc]
  have h := choose_fac p.1 p.2
  have h1 : (p.1.factorial : ℂ) ≠ 0 := by exact_mod_cast p.1.factorial_ne_zero
  have h2 : (p.2.factorial : ℂ) ≠ 0 := by exact_mod_cast p.2.factorial_ne_zero
  have I0 := Complex.I_ne_zero
  calc _ = (Complex.I ^ (p.1 + p.2) - (-Complex.I) ^ (p.1 + p.2)) / (2 * Complex.I) * (((p.1 + p.2).choose p.1 : ℂ) / ((p.1 + p.2).factorial : ℂ)) := by ring
    _ = _ := by rw [h, pow_add, pow_add]; field_simp; ring
theorem cos_add0 : comp cosc (zz + ww) = comp cosc zz * comp cosc ww - comp sinc zz * comp sinc ww := ext_cf fun p => by
  rw [cf_sub, cf_prod, cf_prod, cf_comp_sum]; simp only [coeff_sinc, coeff_cosc]
  have h := choose_fac p.1 p.2
  have h1 : (p.1.factorial : ℂ) ≠ 0 := by exact_mod_cast p.1.factorial_ne_zero
  have h2 : (p.2.factorial : ℂ) ≠ 0 := by exact_mod_cast p.2.factorial_ne_zero
  have I0 := Complex.I_ne_zero
  have I2 := Complex.I_sq
  calc _ = (Complex.I ^ (p.1 + p.2) + (-Complex.I) ^ (p.1 + p.2)) / 2 * (((p.1 + p.2).choose p.1 : ℂ) / ((p.1 + p.2).factorial : ℂ)) := by ring
    _ = _ := by
      rw [h, pow_add, pow_add]; field_simp; rw [I2]; ring

theorem gT_XY {A B : DS} (hA : Ord 1 A) (hB : Ord 1 B) : gT A B zz = A ∧ gT A B ww = B := by
  constructor
  · refine (gT_uniq hA _ fun D => ?_).symm
    have := gT_part (W := B) hA zz D
    rcases D with _ | _ | D
    · exact Ord.zero _
    · intro p hp
      have o : Ord 1 (TP A B 1 zz) := by
        rw [TP, sum_range_one, pow_zero, mul_one]
        exact comp_low (fun i hi => by rw [coeff_row, cf_XX, if_neg (by simp)]) hB
      rw [cf_sub, hA p hp, o p hp, sub_self]
    · have e : TP A B (D + 1 + 1) zz = A := by
        rw [TP, sum_eq_single 1 (fun i _ hi => by rw [row_zz, if_neg hi, comp_zero hB, zero_mul])
          (fun h => absurd (mem_range.mpr (by omega)) h), row_zz, if_pos rfl, comp_one hB, one_mul, pow_one]
      rw [e, sub_self]; intro p _; simp
  · refine (gT_uniq hA _ fun D => ?_).symm
    rcases D with _ | D
    · exact Ord.zero _
    · have e : TP A B (D + 1) ww = B := by
        rw [TP, sum_eq_single 0 (fun i _ hi => by rw [row_ww, if_neg hi, comp_zero hB, zero_mul])
          (fun h => absurd (mem_range.mpr (by omega)) h), row_ww, if_pos rfl, pow_zero, mul_one, comp_X hB]
      rw [e, sub_self]; intro p _; simp

section trig
variable {A B : DS} (hA : Ord 1 A) (hB : Ord 1 B)
include hB
theorem Ord.neg' : Ord 1 (-B) := ord1_iff.mpr (by rw [cf_neg, ord1_iff.mp hB, neg_zero])
include hA
theorem sin_add : comp sinc (A + B) = comp sinc A * comp cosc B + comp cosc A * comp sinc B := by
  obtain ⟨x, y⟩ := gT_XY hA hB
  have h := hom_gT hA hB
  have e := congrArg (gT A B) sin_add0
  rwa [h.add, h.mul, h.mul, hom_comp h (ord_X.add ord_ww), hom_comp h ord_X, hom_comp h ord_X, hom_comp h ord_ww, hom_comp h ord_ww, h.add, x, y] at e
theorem cos_add : comp cosc (A + B) = comp cosc A * comp cosc B - comp sinc A * comp sinc B := by
  obtain ⟨x, y⟩ := gT_XY hA hB
  have h := hom_gT hA hB
  have e := congrArg (gT A B) cos_add0
  rwa [h.sub, h.mul, h.mul, hom_comp h (ord_X.add ord_ww), hom_comp h ord_X, hom_comp h ord_X, hom_comp h ord_ww, hom_comp h ord_ww, h.add, x, y] at e
theorem sin_sub : comp sinc (A - B) = comp sinc A * comp cosc B - comp cosc A * comp sinc B := by
  rw [sub_eq_add_neg, sin_add hA (Ord.neg' hB), comp_cos_neg hB, comp_sin_neg hB]; ring
theorem cos_sub : comp cosc (A - B) = comp cosc A * comp cosc B + comp sinc A * comp sinc B := by
  rw [sub_eq_add_neg, cos_add hA (Ord.neg' hB), comp_cos_neg hB, comp_sin_neg hB]; ring
end trig
theorem sc_one {A : DS} (hA : Ord 1 A) : comp sinc A * comp sinc A + comp cosc A * comp cosc A = 1 := by
  rw [← comp_mul hA, ← comp_mul hA, ← comp_add hA, sin_cos, comp_one hA]

/-! ### The equation in terms of the bounce points -/
/-- the normal angle at the bounce point between the chords with directions φ⁻ and φ -/
noncomputable def nrmA (lam : ℂ) (φ : DS) : DS := K (1 / 2) * (rot lam⁻¹ φ + φ)
noncomputable def difA (lam : ℂ) (φ : DS) : DS := K (1 / 2) * (rot lam⁻¹ φ - φ)

section star
variable {lam : ℂ} (hl : lam ≠ 0) {φ : DS} (o : Ord 1 φ)
include o
theorem nrm_ord : Ord 1 (nrmA lam φ) := ((o.mult _).add o).K _
theorem dif_ord : Ord 1 (difA lam φ) := ((o.mult _).sub o).K _
omit o
theorem half2 : K (1 / 2) * 2 = 1 := by rw [show (2 : DS) = K 2 by rw [K, map_ofNat], K_mul]; norm_num [K_one]
theorem nd_sub : nrmA lam φ - difA lam φ = φ := by rw [nrmA, difA]; linear_combination φ * half2
theorem nd_add : nrmA lam φ + difA lam φ = rot lam⁻¹ φ := by rw [nrmA, difA]; linear_combination rot lam⁻¹ φ * half2
include hl
theorem rot_nrm : rot lam (nrmA lam φ) = K (1 / 2) * (φ + rot lam φ) := by
  rw [nrmA, (hom_rot hl).K, (hom_rot hl).add, rot_rot, mul_inv_cancel₀ hl, rot_one']
theorem rot_dif : rot lam (difA lam φ) = K (1 / 2) * (φ - rot lam φ) := by
  rw [difA, (hom_rot hl).K, (hom_rot hl).sub, rot_rot, mul_inv_cancel₀ hl, rot_one']
include o
/-- 2(∂₂S(φ⁻,φ) + ∂₁S(φ,φ⁺)) = (x + x⁺) cos φ - (h + h⁺) sin φ, where (x, h) is the bounce point. -/
theorem star (g : PowerSeries ℂ) : 2 * EL lam g φ =
    (comp (px g) (nrmA lam φ) + rot lam (comp (px g) (nrmA lam φ))) * comp cosc φ -
      (comp (py g) (nrmA lam φ) + rot lam (comp (py g) (nrmA lam φ))) * comp sinc φ := by
  have on := nrm_ord (lam := lam) o
  have od := dif_ord (lam := lam) o
  have R := hom_rot hl
  have on' := R.ord 1 _ on
  have od' := R.ord 1 _ od
  have e : ∀ c, rot lam (comp c (nrmA lam φ)) = comp c (rot lam (nrmA lam φ)) := hom_comp R on
  have s2 : rot lam (nrmA lam φ) + rot lam (difA lam φ) = φ := by rw [← R.add, nd_add, rot_rot, mul_inv_cancel₀ hl, rot_one']
  have a1 := sin_sub on od; rw [nd_sub] at a1
  have a2 := cos_sub on od; rw [nd_sub] at a2
  have b1 := sin_add on' od'; rw [s2] at b1
  have b2 := cos_add on' od'; rw [s2] at b2
  have u := sc_one on
  have u' := sc_one on'
  rw [EL, ← rot_nrm hl, ← rot_dif hl, ← nrmA, ← difA, e, e]
  have p1 : ∀ {G : DS}, Ord 1 G → comp (px g) G = comp g G * comp sinc G + comp (dd g) G * comp cosc G := fun h => by rw [px, comp_add h, comp_mul h, comp_mul h]
  have p2 : ∀ {G : DS}, Ord 1 G → comp (py g) G = comp g G * comp cosc G - comp (dd g) G * comp sinc G := fun h => by rw [py, comp_sub _ _ h, comp_mul h, comp_mul h]
  rw [p1 on, p1 on', p2 on, p2 on']
  set m := nrmA lam φ
  set d := difA lam φ
  set m' := rot lam m
  set d' := rot lam d
  have t := half2
  linear_combination (comp (dd g) m * comp cosc d + comp g m * comp sinc d + comp (dd g) m' * comp cosc d' - comp g m' * comp sinc d') * t
    - (comp g m * comp sinc m + comp (dd g) m * comp cosc m) * a2 + (comp g m * comp cosc m - comp (dd g) m * comp sinc m) * a1
    - (comp g m' * comp sinc m' + comp (dd g) m' * comp cosc m') * b2 + (comp g m' * comp cosc m' - comp (dd g) m' * comp sinc m') * b1
    - (comp (dd g) m * comp cosc d + comp g m * comp sinc d) * u - (comp (dd g) m' * comp cosc d' - comp g m' * comp sinc d') * u'
end star

/-! ### The reflection z, w ↦ -z, -w -/
theorem par_iff {G : DS} : rot (-1) G = -G ↔ OddS G := by
  have h : ∀ p : ℕ × ℕ, cf (rot (-1) G) p = (-1) ^ (p.1 + p.2) * cf G p := fun p => by
    rw [cf_rot, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, pow_add]
    rcases Nat.even_or_odd p.2 with e | e
    · rw [e.neg_one_pow]; simp
    · rw [e.neg_one_pow]; simp [div_neg]
  constructor
  · intro e p hp
    have := congrArg (fun F => cf F p) e
    simp only [h, hp.neg_one_pow, cf_neg] at this
    linear_combination this / 2
  · intro o; refine ext_cf fun p => ?_
    rw [h, cf_neg]
    rcases Nat.even_or_odd (p.1 + p.2) with e | e
    · rw [o p e]; simp
    · rw [e.neg_one_pow]; ring
theorem rot_neg (lam : ℂ) (G : DS) : rot (-lam) G = rot lam (rot (-1) G) := by rw [rot_rot, mul_neg_one]
theorem comp_flip (c : PowerSeries ℂ) {G : DS} (o : Ord 1 G) : comp c (-G) = comp (flip c) G := ext_cf fun p => by
  rw [cf_comp o.neg1, cf_comp o]
  refine sum_congr rfl fun i _ => ?_
  have : (-G) ^ i = K ((-1) ^ i) * G ^ i := by
    rw [neg_pow]; congr 1; simp [K]
  rw [coeff_flip, this, cf_K_mul]; ring
theorem par_comp {G : DS} (o : Ord 1 G) (h : rot (-1) G = -G) (c : PowerSeries ℂ) : rot (-1) (comp c G) = comp (flip c) G := by
  rw [hom_comp (hom_rot (by norm_num)) o, h, comp_flip _ o]
theorem flip_rot (lam : ℂ) (G : DS) : rot (-1) (rot lam G) = rot lam (rot (-1) G) := by rw [rot_rot, rot_rot, mul_comm]
theorem two_ne : (2 : DS) ≠ 0 := fun h => by have := congrArg (· * K (1 / 2)) h; simp only [zero_mul] at this; rw [mul_comm, half2] at this; exact one_ne_zero this
theorem rot_lin (lam : ℂ) (hl : lam ≠ 0) (G : DS) : rot lam (-G) = -rot lam G := (hom_rot hl).neg G

/-- the sum of the unit vectors of the two chords at a bounce point -/
theorem chords_sum {lam : ℂ} (hl : lam ≠ 0) {φ : DS} (o : Ord 1 φ) :
    rot lam⁻¹ (comp sinc φ) + comp sinc φ = 2 * (comp sinc (nrmA lam φ) * comp cosc (difA lam φ)) ∧
    rot lam⁻¹ (comp cosc φ) + comp cosc φ = 2 * (comp cosc (nrmA lam φ) * comp cosc (difA lam φ)) := by
  have on := nrm_ord (lam := lam) o
  have od := dif_ord (lam := lam) o
  have R := hom_rot (inv_ne_zero hl)
  have a1 := sin_sub on od; rw [nd_sub] at a1
  have a2 := cos_sub on od; rw [nd_sub] at a2
  have b1 := sin_add on od; rw [nd_add] at b1
  have b2 := cos_add on od; rw [nd_add] at b2
  rw [hom_comp R o, hom_comp R o, a1, a2, b1, b2]
  constructor <;> ring

/-- **From the support function to the graph.** A solution (g, φ) of the equation of Theorem 1.2 with multiplier λ gives a solution of
Treschev's equation with multiplier -λ; χ is the abscissa of the bounce point. -/
theorem to_graph {lam : ℂ} (hl : lam ≠ 0) {g F : PowerSeries ℂ} {φ : DS} (r : Reg g) (hF : IsGraph g F) (o : Ord 1 φ) (oφ : OddS φ)
    (E : EL lam g φ = 0) {f₀ : ℝ} (g0 : coeff 0 g = ((-f₀ : ℝ) : ℂ)) :
    OddS (comp (px g) (nrmA lam φ)) ∧ ∃ l : DS, l ^ 2 = chordSq F (comp (px g) (nrmA lam φ)) (rot (-lam) (comp (px g) (nrmA lam φ))) ∧
      cf l (0, 0) = ((-2 * f₀ : ℝ) : ℂ) ∧
      force F (comp (px g) (nrmA lam φ)) (rot (-lam)⁻¹ (comp (px g) (nrmA lam φ))) * l +
        force F (comp (px g) (nrmA lam φ)) (rot (-lam) (comp (px g) (nrmA lam φ))) * rot (-lam)⁻¹ l = 0 := by
  have S := star hl o g
  rw [E, mul_zero] at S
  obtain ⟨e1, e2⟩ := chords_sum hl o
  have on := nrm_ord (lam := lam) o
  have od := dif_ord (lam := lam) o
  have N := hom_rot (μ := -1) (by norm_num)
  have li := inv_ne_zero hl
  have R := hom_rot hl
  have R' := hom_rot li
  have p0 := px0 r.even
  have nφ := par_iff.mpr oφ
  have nm : rot (-1) (nrmA lam φ) = -nrmA lam φ := by rw [nrmA, N.K, N.add, flip_rot, nφ, rot_lin _ li]; ring
  set m := nrmA lam φ
  set d := difA lam φ
  set χ := comp (px g) m with hχ
  set h := comp (py g) m with hh
  have oχ : Ord 1 χ := comp_ord on _ p0
  have nχ : rot (-1) χ = -χ := by rw [hχ, par_comp on nm, flip_px r.even, comp_negl on]
  have nh : rot (-1) h = h := by rw [hh, par_comp on nm, flip_py r.even]
  have Fχ : comp F χ = -h := by rw [hχ, ← comp_subst on F _ p0, show F.subst (px g) = -py g from hF, comp_negl on]
  have sl : comp (dd F) χ * comp cosc m = comp sinc m := by rw [hχ, ← comp_subst on _ _ p0, ← comp_mul on, slope r hF]
  have r1 : rot (-lam) χ = -rot lam χ := by rw [rot_neg, nχ, rot_lin _ hl]
  have r2 : rot (-lam)⁻¹ χ = -rot lam⁻¹ χ := by rw [inv_neg, rot_neg, nχ, rot_lin _ li]
  have f1 : comp F (-rot lam χ) = -rot lam h := by
    rw [← r1, ← hom_comp (hom_rot (neg_ne_zero.mpr hl)) oχ, Fχ, rot_lin _ (neg_ne_zero.mpr hl), rot_neg, nh]
  have f2 : comp F (-rot lam⁻¹ χ) = -rot lam⁻¹ h := by
    have n := inv_ne_zero (neg_ne_zero.mpr hl)
    rw [← r2, ← hom_comp (hom_rot n) oχ, Fχ, rot_lin _ n, inv_neg, rot_neg, nh]
  have cc : cf (comp cosc φ) (0, 0) = 1 := by rw [cf00_comp o, cos0]
  have cn : comp cosc φ ≠ 0 := ne0 (by rw [cc]; exact one_ne_zero)
  obtain ⟨I, hI⟩ := ds_inv (G := comp cosc φ) (by rw [cc]; exact one_ne_zero)
  set l := (h + rot lam h) * I with hl'
  have l1 : l * comp cosc φ = h + rot lam h := by rw [hl']; linear_combination (h + rot lam h) * hI
  have l2 : l * comp sinc φ = χ + rot lam χ := mul_right_cancel₀ cn (by linear_combination comp sinc φ * l1 + S)
  have nl : rot (-1) l = l := by
    refine mul_right_cancel₀ cn ?_
    have := congrArg (rot (-1)) l1
    rw [N.mul, N.add, flip_rot, nh, par_comp o nφ, flip_cos] at this
    rw [this, l1]
  have u := sc_one o
  refine ⟨par_iff.mp nχ, l, ?_, ?_, ?_⟩
  · rw [chordSq, r1, Fχ, f1]
    linear_combination -l ^ 2 * u + (l * comp sinc φ + (χ + rot lam χ)) * l2 + (l * comp cosc φ + (h + rot lam h)) * l1
  · have := congrArg (fun G => cf G (0, 0)) l1
    simp only [cf00_mul, cc, cf_add, cf00_rot] at this
    rw [hh, cf00_comp on, py0, g0] at this
    rw [mul_one] at this; rw [this]; push_cast; ring
  · have k1 := congrArg (rot lam⁻¹) l1
    have k2 := congrArg (rot lam⁻¹) l2
    rw [R'.mul, R'.add, rot_inv hl] at k1 k2
    have cm : comp cosc m ≠ 0 := ne0 (by rw [cf00_comp on, cos0]; exact one_ne_zero)
    have ll : rot (-lam)⁻¹ l = rot lam⁻¹ l := by rw [inv_neg, rot_neg, nl]
    rw [force, force, r1, r2, Fχ, f1, f2, ll]
    refine mul_right_cancel₀ cm ?_
    linear_combination -l * comp cosc m * k2 - rot lam⁻¹ l * comp cosc m * l2 + comp (dd F) χ * comp cosc m * l * k1 +
      comp (dd F) χ * comp cosc m * rot lam⁻¹ l * l1 + l * rot lam⁻¹ l * comp cosc m * e1 - l * rot lam⁻¹ l * comp (dd F) χ * comp cosc m * e2 -
      2 * l * rot lam⁻¹ l * comp cosc m * comp cosc d * sl

theorem cf10_mul (A B : DS) : cf (A * B) (1, 0) = cf A (0, 0) * cf B (1, 0) + cf A (1, 0) * cf B (0, 0) := by
  rw [cf_mul]; simp [Finset.Nat.antidiagonal_succ]
theorem cf01_mul (A B : DS) : cf (A * B) (0, 1) = cf A (0, 0) * cf B (0, 1) + cf A (0, 1) * cf B (0, 0) := by
  rw [cf_mul]; simp [Finset.Nat.antidiagonal_succ]
theorem cf1_comp (c : PowerSeries ℂ) {G : DS} (o : Ord 1 G) {p : ℕ × ℕ} (hp : p.1 + p.2 = 1) : cf (comp c G) p = coeff 1 c * cf G p := by
  have : p ≠ (0, 0) := by rintro rfl; simp at hp
  rw [cf_comp o, hp, sum_range_succ, sum_range_one, pow_zero, pow_one, cf_one, if_neg this, mul_zero, zero_add]

set_option maxHeartbeats 800000 in
/-- **From the graph to the support function.** Every solution of Treschev's equation with multiplier -λ comes from a solution of the
equation of Theorem 1.2 with multiplier λ. -/
theorem of_graph {lam : ℂ} (hl : lam ≠ 0) (h1 : lam ≠ -1) {f₀ : ℝ} (hf : f₀ ≠ 0) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {F : PowerSeries ℂ} {χ : DS}
    (s : GraphSol (-lam) f₀ a b F χ) : ∃ (g : PowerSeries ℂ) (φ : DS), Reg g ∧ IsGraph g F ∧ coeff 0 g = ((-f₀ : ℝ) : ℂ) ∧
      Ord 1 φ ∧ cf φ (1, 0) ≠ 0 ∧ cf φ (0, 1) ≠ 0 ∧ EL lam g φ = 0 ∧ comp (px g) (nrmA lam φ) = χ := by
  have N := hom_rot (μ := -1) (by norm_num)
  have li := inv_ne_zero hl
  have R := hom_rot hl
  have R' := hom_rot li
  have nl0 := neg_ne_zero.mpr hl
  have oχ : Ord 1 χ := ord1_iff.mpr (s.odd (0, 0) (by simp))
  have nχ := par_iff.mpr s.odd
  have fF : flip F = F := flip_even.mpr s.even
  set u := comp F χ with hu
  have nu : rot (-1) u = u := by rw [hu, par_comp oχ nχ, fF]
  have r1 : rot (-lam) χ = -rot lam χ := by rw [rot_neg, nχ, rot_lin _ hl]
  have r2 : rot (-lam)⁻¹ χ = -rot lam⁻¹ χ := by rw [inv_neg, rot_neg, nχ, rot_lin _ li]
  have f1 : comp F (-rot lam χ) = rot lam u := by rw [← r1, ← hom_comp (hom_rot nl0) oχ, ← hu, rot_neg, nu]
  have f2 : comp F (-rot lam⁻¹ χ) = rot lam⁻¹ u := by rw [← r2, ← hom_comp (hom_rot (inv_ne_zero nl0)) oχ, ← hu, inv_neg, rot_neg, nu]
  obtain ⟨l, L2, L0, E⟩ := s.conj
  have c0 : ((-2 * f₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hf
  have ln : cf l (0, 0) ≠ 0 := by rw [L0]; exact c0
  have l0 := ne0 ln
  rw [chordSq, r1, f1, ← hu] at L2
  have nl : rot (-1) l = l := by
    refine chord_unique (by rw [cf00_rot]; exact ln) ?_ (cf00_rot _ _).symm
    rw [L2, sq, ← N.mul, ← sq, L2, N.add, sq, sq, N.mul, N.mul, N.sub, N.add, rot_lin _ (by norm_num), flip_rot, flip_rot, nu, nχ, rot_lin _ hl]; ring
  have ll : rot (-lam)⁻¹ l = rot lam⁻¹ l := by rw [inv_neg, rot_neg, nl]
  -- the direction of the chord
  obtain ⟨I, hI⟩ := ds_inv ln
  obtain ⟨V, V0, -, -, hV, -⟩ := exists_cinv sin0 (by rw [sin1]; exact one_ne_zero)
  set σ := (χ + rot lam χ) * I
  have oσ : Ord 1 σ := (oχ.add (R.ord 1 _ oχ)).mulr _
  set φ := comp V σ
  have o : Ord 1 φ := comp_ord oσ _ V0
  have sφ : comp sinc φ = σ := by
    change comp sinc (comp V σ) = σ
    rw [← comp_subst oσ _ _ V0, hV, comp_X oσ]
  have k2 : l * comp sinc φ = χ + rot lam χ := by rw [sφ]; linear_combination (χ + rot lam χ) * hI
  have one := sc_one o
  have cc : cf (comp cosc φ) (0, 0) = 1 := by rw [cf00_comp o, cos0]
  have u0 : cf u (0, 0) = f₀ := by rw [hu, cf00_comp oχ, s.value]
  have k1 : l * comp cosc φ = -(u + rot lam u) := by
    refine chord_unique (by rw [cf00_mul, cc, mul_one]; exact ln) ?_ ?_
    · linear_combination l ^ 2 * one - (l * comp sinc φ + (χ + rot lam χ)) * k2 + L2
    · rw [cf00_mul, cc, L0, cf_neg, cf_add, cf00_rot, u0]; push_cast; ring
  -- the normal angle
  have on := nrm_ord (lam := lam) o
  have od := dif_ord (lam := lam) o
  obtain ⟨e1, e2⟩ := chords_sum hl o
  set m := nrmA lam φ with hm
  set d := difA lam φ
  have sl : comp (dd F) χ * comp cosc m = comp sinc m := by
    have K1 := congrArg (rot lam⁻¹) k1
    have K2 := congrArg (rot lam⁻¹) k2
    rw [R'.mul, R'.add, rot_inv hl] at K2
    rw [R'.mul, rot_lin _ li, R'.add, rot_inv hl] at K1
    rw [force, force, r1, r2, f1, f2, ll, ← hu] at E
    have n1 : l * rot lam⁻¹ l * (2 * comp cosc d) ≠ 0 :=
      mul_ne_zero (mul_ne_zero l0 (ne0 (by rw [cf00_rot]; exact ln))) (mul_ne_zero two_ne (ne0 (by rw [cf00_comp od, cos0]; exact one_ne_zero)))
    refine mul_left_cancel₀ n1 ?_
    linear_combination -E - l * K2 - rot lam⁻¹ l * k2 + comp (dd F) χ * l * K1 + comp (dd F) χ * rot lam⁻¹ l * k1 +
      l * rot lam⁻¹ l * e1 - l * rot lam⁻¹ l * comp (dd F) χ * e2
  -- linear parts
  have h2 : 1 + lam ≠ 0 := fun h => h1 (by linear_combination h)
  have h3 : 1 + lam⁻¹ ≠ 0 := fun h => h2 (by field_simp at h; linear_combination h)
  have φ10 : cf φ (1, 0) ≠ 0 := fun z => by
    have := congrArg (fun G => cf G (1, 0)) k2
    simp only [cf10_mul, cf1_comp sinc o (p := (1, 0)) rfl, cf00_comp o, sin0, z, cf_add, cf_rot, s.lin1] at this
    apply mul_ne_zero ha h2; norm_num at this; linear_combination -this
  have φ01 : cf φ (0, 1) ≠ 0 := fun z => by
    have := congrArg (fun G => cf G (0, 1)) k2
    simp only [cf01_mul, cf1_comp sinc o (p := (0, 1)) rfl, cf00_comp o, sin0, z, cf_add, cf_rot, s.lin2] at this
    apply mul_ne_zero hb h3; norm_num at this; linear_combination -this
  have m10 : cf m (1, 0) ≠ 0 := by
    have : cf m (1, 0) = 1 / 2 * (cf φ (1, 0) * (1 + lam⁻¹)) := by rw [hm, nrmA, cf_K_mul, cf_add, cf_rot]; norm_num; ring
    rw [this]; exact mul_ne_zero (by norm_num) (mul_ne_zero φ10 h3)
  have F1 : coeff 0 (dd F) = 0 := by rw [coeff_dd, s.even 1 odd_one, zero_mul]
  have F2 : coeff 2 F ≠ 0 := fun z => m10 (by
    have := congrArg (fun G => cf G (1, 0)) sl
    simp only [cf10_mul, cf1_comp _ on (p := (1, 0)) rfl, cf1_comp _ oχ (p := (1, 0)) rfl, cf00_comp on, cf00_comp oχ, F1, sin1] at this
    rw [show coeff 1 (dd F) = 0 by rw [coeff_dd, z, zero_mul]] at this
    linear_combination -this)
  obtain ⟨g, A, rg, hg, g0, -, A0, pA, TA⟩ := support_of_graph s.even F2
  obtain ⟨T, W, hT, T0, W0, -, -, wt, -, -⟩ := exists_arctan
  have mA : m = comp A χ := by
    have cm : comp cosc m ≠ 0 := ne0 (by rw [cf00_comp on, cos0]; exact one_ne_zero)
    have t : comp T m = comp T (comp A χ) := by
      rw [← comp_subst oχ _ _ A0, TA T hT]
      exact mul_right_cancel₀ cm (by rw [← comp_mul on, hT, sl])
    have w : ∀ {G : DS}, Ord 1 G → comp W (comp T G) = G := fun {G} oG => by rw [← comp_subst oG _ _ T0, wt, comp_X oG]
    rw [← w on, t, w (comp_ord oχ _ A0)]
  have xm : comp (px g) m = χ := by rw [mA, ← comp_subst oχ _ _ A0, pA, comp_X oχ]
  have ym : comp (py g) m = -u := by
    have : py g = -F.subst (px g) := by rw [show F.subst (px g) = -py g from hg, neg_neg]
    rw [this, comp_negl on, comp_subst on _ _ (px0 rg.even), xm]
  refine ⟨g, φ, rg, hg, by rw [g0, s.value]; push_cast; ring, o, φ10, φ01, ?_, xm⟩
  have S := star hl o g
  rw [← hm, xm, ym, rot_lin _ hl] at S
  refine (mul_eq_zero.mp (S.trans ?_)).resolve_left two_ne
  linear_combination -comp cosc φ * k2 + comp sinc φ * k1
end Treschev
