import Treschev.Table.GraphEq
set_option linter.deprecated false

/-! # A real convergent conjugacy

The conjugacy is defined up to a change (z,w) ↦ (z α(zw), w α(zw)). We choose α so that the resonant part of φ is z + w. Such a φ is
unique, so it is symmetric and real; it is convergent since α is. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-! ### Convergence of F(Z, W) -/
theorem gT_le {r y : ℝ} {Z W : DS} (hZ : Ord 1 Z) (hW : Ord 1 W) (nZ : nm r Z ≤ ENNReal.ofReal y) (nW : nm r W ≤ ENNReal.ofReal y)
    (F : DS) : nm r (gT Z W F) ≤ nm y F := by
  have t : ∀ a, nm r (comp (row a F) W * Z ^ a) ≤ ∑' b, ‖cf F (a, b)‖ₑ * ENNReal.ofReal y ^ (a + b) := fun a => by
    refine (nm_mul _ _ _).trans ((mul_le_mul' (comp_le _ hW nW) ((nm_pow_le r Z a).trans (pow_le_pow_left' nZ a))).trans (le_of_eq ?_))
    rw [n1, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun b => by rw [coeff_row, pow_add]; ring
  calc nm r (gT Z W F) ≤ ∑' p : ℕ × ℕ, ∑' a, ‖cf (comp (row a F) W * Z ^ a) p‖ₑ * ENNReal.ofReal r ^ (p.1 + p.2) := by
        rw [nm]
        refine ENNReal.tsum_le_tsum fun p => ?_
        rw [ENNReal.tsum_mul_right]
        refine mul_le_mul' ?_ le_rfl
        rw [gT, cf_ofCf, TP, cf_sum]
        exact (enorm_sum_le _ _).trans (ENNReal.sum_le_tsum _)
    _ = ∑' a, nm r (comp (row a F) W * Z ^ a) := by rw [ENNReal.tsum_comm]; rfl
    _ ≤ ∑' a, ∑' b, ‖cf F (a, b)‖ₑ * ENNReal.ofReal y ^ (a + b) := ENNReal.tsum_le_tsum t
    _ = nm y F := by rw [nm, ENNReal.tsum_prod']
theorem Cv.gT {Z W F : DS} (hZ : Ord 1 Z) (hW : Ord 1 W) (cZ : Cv Z) (cW : Cv W) (cF : Cv F) : Cv (gT Z W F) := by
  obtain ⟨y, y0, h⟩ := cF
  obtain ⟨r, r0, a⟩ := cZ.tiny hZ y0
  obtain ⟨r', r0', b⟩ := cW.tiny hW y0
  have m0 : 0 < min r r' := lt_min r0 r0'
  exact ⟨_, m0, ne_top_of_le_ne_top h (gT_le hZ hW (a _ m0 (min_le_left _ _)) (b _ m0 (min_le_right _ _)) F)⟩

/-! ### Modes -/
/-- the part of F with p - q = j -/
noncomputable def mode (j : ℤ) (F : DS) : DS := mult (fun p => if (p.1 : ℤ) - p.2 = j then 1 else 0) F
theorem cf_mode (j : ℤ) (F : DS) (p) : cf (mode j F) p = if (p.1 : ℤ) - p.2 = j then cf F p else 0 := by
  rw [mode, cf_mult]; split_ifs <;> simp
theorem two_zpow_inj {s j : ℤ} (h : (2 : ℂ) ^ s = 2 ^ j) : s = j := by
  have := congrArg norm h
  rw [norm_zpow, norm_zpow, Complex.norm_ofNat] at this
  exact zpow_right_injective₀ (by norm_num) (by norm_num) this
theorem mode_gT {Z W : DS} (hZ : Ord 1 Z) (hW : Ord 1 W) (rZ : rot 2 Z = K 2 * Z) (rW : rot 2 W = K 2⁻¹ * W) (j : ℤ) (F : DS) :
    mode j (gT Z W F) = gT Z W (mode j F) := by
  have T := hom_gT hZ hW
  have c := gT_rot hZ hW (two_ne_zero (α := ℂ)) rZ rW
  set E : DS := mult (fun p => if (p.1 : ℤ) - p.2 = j then 0 else ((2 : ℂ) ^ ((p.1 : ℤ) - p.2) - 2 ^ j)⁻¹) F
  have e : F = mode j F + (rot 2 E - K (2 ^ j) * E) := ext_cf fun p => by
    rw [cf_add, cf_sub, cf_mode, cf_rot, cf_K_mul, cf_mult]
    split_ifs with h
    · simp
    · have : (2 : ℂ) ^ ((p.1 : ℤ) - p.2) - 2 ^ j ≠ 0 := fun h' => h (two_zpow_inj (sub_eq_zero.mp h'))
      field_simp; ring
  have a : gT Z W F = gT Z W (mode j F) + (rot 2 (gT Z W E) - K (2 ^ j) * gT Z W E) := by
    conv_lhs => rw [e]
    rw [T.add, T.sub, T.K, c]
  have b : rot 2 (gT Z W (mode j F)) = K (2 ^ j) * gT Z W (mode j F) := by
    rw [c, ← T.K]; congr 1
    refine ext_cf fun p => ?_
    rw [cf_rot, cf_K_mul, cf_mode]; split_ifs with h
    · rw [h]
    · simp
  refine ext_cf fun p => ?_
  rw [cf_mode]
  split_ifs with h
  · rw [a, cf_add, cf_sub, cf_rot, cf_K_mul, h]; ring
  · have := congrArg (fun G => cf G p) b
    simp only [cf_rot, cf_K_mul] at this
    have n : (2 : ℂ) ^ ((p.1 : ℤ) - p.2) - 2 ^ j ≠ 0 := fun h' => h (two_zpow_inj (sub_eq_zero.mp h'))
    exact ((mul_eq_zero.mp (by linear_combination this : ((2 : ℂ) ^ ((p.1 : ℤ) - p.2) - 2 ^ j) * _ = 0)).resolve_left n).symm

/-! ### The equation under homomorphisms -/
theorem EL_hom {T : DS → DS} (hT : Hom T) {lam : ℂ} (hl : lam ≠ 0) (f : PowerSeries ℂ) {φ : DS} (o : Ord 1 φ)
    (r1 : ∀ F, T (rot lam F) = rot lam (T F)) (r2 : ∀ F, T (rot lam⁻¹ F) = rot lam⁻¹ (T F)) : T (EL lam f φ) = EL lam f (T φ) := by
  have k : T (K (1 / 2)) = K (1 / 2) := by have := hT.K (1 / 2) 1; rw [hT.one, mul_one] at this; exact this
  have o1 : Ord 1 (rot lam φ) := o.mult _
  have o2 : Ord 1 (rot lam⁻¹ φ) := o.mult _
  rw [EL, EL]
  simp only [hT.add, hT.sub, hT.mul, k, hom_comp hT ((o2.add o).K _), hom_comp hT ((o2.sub o).K _), hom_comp hT ((o.add o1).K _),
    hom_comp hT ((o.sub o1).K _), r1, r2]
theorem EL_sw {lam : ℂ} (f : PowerSeries ℂ) {φ : DS} (o : Ord 1 φ) : sw (EL lam f φ) = EL lam f (sw φ) := by
  rw [← EL_inv lam f (hom_sw.ord 1 _ o)]
  have k : sw (K (1 / 2)) = K (1 / 2) := by have := sw_K (1 / 2) 1; rw [hom_sw.one, mul_one] at this; exact this
  have o1 : Ord 1 (rot lam φ) := o.mult _
  have o2 : Ord 1 (rot lam⁻¹ φ) := o.mult _
  rw [EL, EL]
  simp only [hom_sw.add, hom_sw.sub, hom_sw.mul, k, hom_comp hom_sw ((o2.add o).K _), hom_comp hom_sw ((o2.sub o).K _), hom_comp hom_sw ((o.add o1).K _),
    hom_comp hom_sw ((o.sub o1).K _), sw_rot, inv_inv]
theorem EL_smul (lam c : ℂ) (f : PowerSeries ℂ) {φ : DS} (o : Ord 1 φ) : EL lam (PowerSeries.C c * f) φ = K c * EL lam f φ := by
  have d : dd (PowerSeries.C c * f) = PowerSeries.C c * dd f := by
    rw [dd_mul, show dd (PowerSeries.C c) = 0 from derivative_C]; ring
  have o1 : Ord 1 (rot lam φ) := o.mult _
  have o2 : Ord 1 (rot lam⁻¹ φ) := o.mult _
  rw [EL, EL, d]; simp only [comp_smul ((o2.add o).K _), comp_smul ((o.add o1).K _)]; ring

/-- the scaling z ↦ tz, w ↦ t'w -/
noncomputable def scl (t t' : ℂ) (F : DS) : DS := mult (fun p => t ^ p.1 * t' ^ p.2) F
theorem cf_scl (t t' : ℂ) (F : DS) (p) : cf (scl t t' F) p = t ^ p.1 * t' ^ p.2 * cf F p := cf_mult _ _ _
theorem hom_scl (t t' : ℂ) : Hom (scl t t') := by
  refine ⟨fun F H => ext_cf fun p => by simp only [cf_scl, cf_add]; ring, fun F H => ext_cf fun p => ?_,
    fun c F => ext_cf fun p => by simp only [cf_scl, cf_K_mul]; ring, ext_cf fun p => ?_, fun _ _ h => h.mult _⟩
  · rw [cf_scl, cf_mul, cf_mul, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at ha hb
    rw [cf_scl, cf_scl, ← ha, ← hb, pow_add, pow_add]; ring
  · rw [cf_scl, cf_one]; split_ifs with h
    · subst h; simp
    · simp
theorem scl_rot (t t' ν : ℂ) (F : DS) : scl t t' (rot ν F) = rot ν (scl t t' F) := ext_cf fun p => by
  rw [cf_scl, cf_rot, cf_rot, cf_scl]; ring
theorem Cv.scl {F : DS} (h : Cv F) (t t' : ℂ) : Cv (scl t t' F) := by
  obtain ⟨r, r0, h⟩ := h
  set M := ‖t‖ + ‖t'‖ + 1
  have M0 : 0 < M := by positivity
  refine ⟨r / M, by positivity, ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun p => ?_)⟩
  rw [cf_scl, enorm_mul, mul_comm ‖t ^ p.1 * t' ^ p.2‖ₑ, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow r0.le, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a : ‖t ^ p.1 * t' ^ p.2‖ ≤ M ^ (p.1 + p.2) := by
    rw [norm_mul, norm_pow, norm_pow, pow_add]
    have := norm_nonneg t; have := norm_nonneg t'
    gcongr <;> linarith
  calc _ ≤ M ^ (p.1 + p.2) * (r / M) ^ (p.1 + p.2) := by gcongr
    _ = r ^ (p.1 + p.2) := by rw [← mul_pow, mul_div_cancel₀ _ M0.ne']

/-! ### Uniqueness of the normalized conjugacy -/
theorem ord_one {φ : DS} (h : cf φ (0, 0) = 0) : Ord 1 φ := ord1_iff.mpr h
theorem conj_unique {θ γ τ : ℝ} (hγ : 0 < γ) (hd : Dio (Complex.exp (θ * Complex.I)) γ τ) {f : PowerSeries ℂ} {φ φ' : DS}
    (h : Formal (Complex.exp (θ * Complex.I)) f φ) (h' : Formal (Complex.exp (θ * Complex.I)) f φ')
    (m1 : mode 1 φ = mode 1 φ') (m2 : mode (-1) φ = mode (-1) φ') : φ' = φ := by
  have hl : Complex.exp (θ * Complex.I) = mu θ * mu θ := by rw [mu, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hl] at h h' hd
  have μ0 : mu θ ≠ 0 := Complex.exp_ne_zero _
  have two : mu θ + (mu θ)⁻¹ = 2 * (Real.cos (θ / 2) : ℝ) := by
    rw [mu, ← Complex.exp_neg, Complex.ofReal_cos, Complex.two_cos, neg_mul]
  have hθ : Real.cos (θ / 2) ≠ 0 := fun h => by
    rw [h, Complex.ofReal_zero, mul_zero] at two
    refine dio_ne hγ hd 2 (by norm_num) ?_
    have hi := mul_inv_cancel₀ μ0
    have : mu θ * mu θ = -1 := by linear_combination mu θ * two - hi
    rw [this]; norm_num
  have c0 : ((Real.cos (θ / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hθ
  have hκ : ka θ * (mu θ + (mu θ)⁻¹) = 1 := by rw [two, ka]; field_simp
  have κ0 : ka θ ≠ 0 := fun h => by rw [h, zero_mul] at hκ; exact zero_ne_one hκ
  set q := PowerSeries.rescale (ka θ)⁻¹ f
  have q1 : coeff 1 q = 0 := by rw [PowerSeries.coeff_rescale, h.even 1 odd_one, mul_zero]
  have q0 : coeff 0 q = 1 := by rw [PowerSeries.coeff_rescale, h.f0]; simp
  have E := h.eq; have E' := h'.eq
  rw [← EL_eq κ0 μ0 f (ord_one h.z0)] at E
  rw [← EL_eq κ0 μ0 f (ord_one h'.z0)] at E'
  have n1 : Nrm φ := ⟨ord_one h.z0, h.z1, h.z2⟩
  have n2 : Nrm φ' := ⟨ord_one h'.z0, h'.z1, h'.z2⟩
  have z1 : mlt (ka θ) (mu θ * mu θ) q 1 = 0 := by
    have := E_deg1 (κ := ka θ) μ0 hκ q1 n1 (p := (1, 0)) rfl
    rw [E, h.z1] at this; simpa using this.symm
  have main : ∀ n, Ord (n + 1) (φ' - φ) := fun n => by
    induction n with
    | zero => exact (n2.o.sub n1.o)
    | succ n ih =>
      intro p hp
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | hp
      · exact ih p hp
      have L := lead_all (κ := ka θ) (q := q) (φ := φ) (u := φ' - φ) (dq := 0) μ0 hκ (n := n + 1) (by omega) n1.o
        (by rw [add_sub_cancel]; exact n2) ih (fun i _ => by simp) hp
      rw [add_sub_cancel, add_zero, E, E', map_zero] at L
      have L' : mlt (ka θ) (mu θ * mu θ) q ((p.1 : ℤ) - p.2) * cf (φ' - φ) p = 0 := by linear_combination -L
      by_cases s1 : (p.1 : ℤ) - p.2 = 1
      · have := congrArg (fun G => cf G p) m1; simp only [cf_mode, if_pos s1] at this
        rw [cf_sub, this, sub_self]
      by_cases s2 : (p.1 : ℤ) - p.2 = -1
      · have := congrArg (fun G => cf G p) m2; simp only [cf_mode, if_pos s2] at this
        rw [cf_sub, this, sub_self]
      exact (mul_eq_zero.mp L').resolve_left (mlt_ne hγ hd (mul_ne_zero μ0 μ0) q0 z1 s1 s2)
  exact eq_of_ord fun D => (main D).mono (by omega)

/-! ### The normal form -/
theorem cf_S (c : PowerSeries ℂ) (p : ℕ × ℕ) : cf (comp c (zz * ww)) p = if p.1 = p.2 then coeff p.1 c else 0 := by
  have h : ∀ i, cf ((zz * ww) ^ i) p = if p = (i, i) then 1 else 0 := fun i => by rw [mul_pow, cf_mono]
  rw [cf_comp ((ord_X.mulr _) : Ord 1 (zz * ww))]; simp only [h]
  rcases p with ⟨a, b⟩
  simp only [Prod.mk.injEq]
  split_ifs with ha
  · rw [sum_eq_single a (fun i _ hi => by rw [if_neg (by rintro ⟨h, _⟩; exact hi h.symm), mul_zero])
      (fun hh => absurd (mem_range.mpr (by omega)) hh)]
    simp [ha]
  · exact sum_eq_zero fun i _ => by rw [if_neg (by rintro ⟨h, h'⟩; exact ha (h.trans h'.symm)), mul_zero]

theorem cv_row {F : DS} (h : Cv F) : Cv (emb (PowerSeries.mk fun k => cf F (k + 1, k))) := by
  obtain ⟨r, r0, h⟩ := h
  refine ⟨min r 1 ^ 2, by positivity, ?_⟩
  have m0 : 0 < min r 1 := lt_min r0 one_pos
  rw [← n1_emb, n1]
  have inj : Function.Injective fun k : ℕ => ((k + 1, k) : ℕ × ℕ) := fun a b e => (Prod.mk.inj e).2
  have a : ∑' k : ℕ, ‖cf F (k + 1, k)‖ₑ * ENNReal.ofReal (min r 1) ^ (k + 1 + k) ≤ nm (min r 1) F :=
    ENNReal.tsum_comp_le_tsum_of_injective inj fun p => ‖cf F p‖ₑ * ENNReal.ofReal (min r 1) ^ (p.1 + p.2)
  have b : nm (min r 1) F ≠ ⊤ := Cv.at h (min_le_left _ _)
  have c : ENNReal.ofReal (min r 1) ≠ 0 := by simpa using m0
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr c) (ne_top_of_le_ne_top b a)) ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => le_of_eq ?_
  rw [coeff_mk, ENNReal.ofReal_pow m0.le, ← pow_mul, show k + 1 + k = 1 + 2 * k by ring, pow_add, pow_one]
  rw [mul_left_comm, ← mul_assoc (ENNReal.ofReal (min r 1))⁻¹, ENNReal.inv_mul_cancel c ENNReal.ofReal_ne_top, one_mul]

/-- A conjugacy with the resonant part z + w is symmetric and real. -/
theorem real_of_modes {θ γ τ : ℝ} (hγ : 0 < γ) (hd : Dio (Complex.exp (θ * Complex.I)) γ τ) {f : PowerSeries ℂ} (hf : ∀ i, (coeff i f).im = 0)
    {ψ : DS} (Fψ : Formal (Complex.exp (θ * Complex.I)) f ψ) (M1 : mode 1 ψ = zz) (M2 : mode (-1) ψ = ww) : sw ψ = ψ ∧ cj ψ = ψ := by
  set lam := Complex.exp (θ * Complex.I)
  have oψ := ord_one Fψ.z0
  have hc : starRingEnd ℂ lam = lam⁻¹ := (Complex.inv_eq_conj (Complex.norm_exp_ofReal_mul_I θ)).symm
  have cf1 : cj1 f = f := by ext i; rw [coeff_cj1]; exact Complex.conj_eq_iff_im.mpr (hf i)
  have m1 : ∀ p : ℕ × ℕ, (p.1 : ℤ) - p.2 = 1 → cf ψ p = if p = (1, 0) then 1 else 0 := fun p hp => by
    have := congrArg (fun G => cf G p) M1; simp only [cf_mode, cf_XX, if_pos hp] at this; exact this
  have m2 : ∀ p : ℕ × ℕ, (p.1 : ℤ) - p.2 = -1 → cf ψ p = if p = (0, 1) then 1 else 0 := fun p hp => by
    have := congrArg (fun G => cf G p) M2; simp only [cf_mode, cf_ww, if_pos hp] at this; exact this
  constructor
  · refine conj_unique hγ hd Fψ ⟨Fψ.even, Fψ.f0, ?_, ?_, ?_, ?_⟩ ?_ ?_
    · rw [cf_sw]; exact Fψ.z0
    · rw [cf_sw]; exact Fψ.z2
    · rw [cf_sw]; exact Fψ.z1
    · rw [← EL_sw f oψ, Fψ.eq]; exact ext_cf fun p => by simp
    · refine ext_cf fun p => ?_
      rw [cf_mode, cf_mode]; split_ifs with hp
      · rw [cf_sw, m1 p hp, m2 p.swap (by simp only [Prod.fst_swap, Prod.snd_swap]; omega)]
        rcases p with ⟨a, b⟩; simp [and_comm]
      · rfl
    · refine ext_cf fun p => ?_
      rw [cf_mode, cf_mode]; split_ifs with hp
      · rw [cf_sw, m2 p hp, m1 p.swap (by simp only [Prod.fst_swap, Prod.snd_swap]; omega)]
        rcases p with ⟨a, b⟩; simp [and_comm]
      · rfl
  · refine conj_unique hγ hd Fψ ⟨Fψ.even, Fψ.f0, ?_, ?_, ?_, ?_⟩ ?_ ?_
    · rw [cf_cj, Fψ.z0, map_zero]
    · rw [cf_cj, Fψ.z1, map_one]
    · rw [cf_cj, Fψ.z2, map_one]
    · have := EL_cj lam f oψ
      rwa [Fψ.eq, map_zero, hc, EL_inv _ _ (cj_ord oψ), cf1, eq_comm] at this
    · refine ext_cf fun p => ?_
      rw [cf_mode, cf_mode]; split_ifs with hp
      · rw [cf_cj, m1 p hp]; split_ifs <;> simp
      · rfl
    · refine ext_cf fun p => ?_
      rw [cf_mode, cf_mode]; split_ifs with hp
      · rw [cf_cj, m2 p hp]; split_ifs <;> simp
      · rfl

set_option maxHeartbeats 800000 in
/-- **A real convergent conjugacy.** -/
theorem real_conj {θ γ τ : ℝ} (hγ : 0 < γ) (hd : Dio (Complex.exp (θ * Complex.I)) γ τ) {f : PowerSeries ℂ} (hf : ∀ i, (coeff i f).im = 0) {φ : DS}
    (h : Formal (Complex.exp (θ * Complex.I)) f φ) (sφ : ∀ p, cf φ p.swap = cf φ p) (oφ : OddS φ) (cφ : Cv φ) :
    ∃ ψ, Formal (Complex.exp (θ * Complex.I)) f ψ ∧ sw ψ = ψ ∧ cj ψ = ψ ∧ OddS ψ ∧ Cv ψ := by
  set lam := Complex.exp (θ * Complex.I)
  have hl : lam ≠ 0 := Complex.exp_ne_zero _
  have o := ord_one h.z0
  -- φ = z r(zw) + w r(zw) + non-resonant terms
  set r : PowerSeries ℂ := PowerSeries.mk fun k => cf φ (k + 1, k) with hr
  have r0 : coeff 0 r = 1 := by rw [hr, coeff_mk]; exact h.z1
  have cr : Cv (emb r) := cv_row cφ
  -- β r(β)² = x and α = 1 / r(β), so that β = x α²
  have b0 : coeff 0 (X * r ^ 2) = 0 := by rw [c0mul, coeff_zero_X, zero_mul]
  have b1 : coeff 1 (X * r ^ 2) ≠ 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, sq, c0mul, r0]; norm_num
  obtain ⟨β, β0, -, -, hβ, cβ⟩ := exists_cinv b0 b1
  have rβ0 : coeff 0 (r.subst β : PowerSeries ℂ) = 1 := by rw [subst_c0 β0, r0]
  set α : PowerSeries ℂ := (r.subst β : PowerSeries ℂ)⁻¹ with hα
  have αr : α * (r.subst β : PowerSeries ℂ) = 1 := by
    rw [hα, PowerSeries.inv_mul_cancel _ (by rw [← coeff_zero_eq_constantCoeff_apply, rβ0]; exact one_ne_zero)]
  have βα : β = X * α ^ 2 := by
    rw [subst_mul (hs1 β0), subst_pow (hs1 β0), sub_X β0] at hβ
    calc β = β * (α * (r.subst β : PowerSeries ℂ)) ^ 2 := by rw [αr, one_pow, mul_one]
      _ = (β * (r.subst β : PowerSeries ℂ) ^ 2) * α ^ 2 := by ring
      _ = _ := by rw [hβ]
  have cβ' : Cv (emb β) := cβ (by rw [map_mul, map_pow]; exact cv_embX.mul (cr.pow 2))
  have cα : Cv (emb α) := cv_inv (by rw [rβ0]; exact one_ne_zero) (cv_subst β0 cr cβ')
  -- the change of variables
  have cX : Cv zz := ⟨1, one_pos, by rw [nm_X]; exact ENNReal.ofReal_ne_top⟩
  have cw : Cv ww := by
    have : ww = sw zz := ext_cf fun p => by rw [cf_sw, cf_ww, cf_XX]; rcases p with ⟨a, b⟩; simp [and_comm]
    rw [this]; exact cX.sw
  set S : DS := zz * ww
  have oS : Ord 1 S := ord_X.mulr _
  set A := comp α S
  have cA : Cv A := cα.comp (cX.mul cw) oS
  set Z : DS := zz * A
  set W : DS := ww * A
  have hZ : Ord 1 Z := ord_X.mulr _
  have hW : Ord 1 W := ord_ww.mulr _
  have rX : ∀ ν : ℂ, rot ν zz = K ν * zz := fun ν => ext_cf fun p => by
    rw [cf_rot, cf_K_mul, cf_XX]; split_ifs with h
    · subst h; simp
    · simp
  have rw' : ∀ ν : ℂ, rot ν ww = K ν⁻¹ * ww := fun ν => ext_cf fun p => by
    rw [cf_rot, cf_K_mul, cf_ww]; split_ifs with h
    · subst h; simp
    · simp
  have rA : ∀ ν : ℂ, rot ν A = A := fun ν => ext_cf fun p => by
    rw [cf_rot, cf_S]; split_ifs with h
    · rw [h, sub_self, zpow_zero, one_mul]
    · simp
  have rZ : ∀ ν : ℂ, ν ≠ 0 → rot ν Z = K ν * Z := fun ν hν => by rw [rot_mul hν, rX, rA, mul_assoc]
  have rW : ∀ ν : ℂ, ν ≠ 0 → rot ν W = K ν⁻¹ * W := fun ν hν => by rw [rot_mul hν, rw', rA, mul_assoc]
  have T := hom_gT hZ hW
  obtain ⟨tX, tw⟩ := gT_XY hZ hW
  have oψ : Ord 1 (gT Z W φ) := T.ord 1 _ o
  have key : A * comp r (Z * W) = 1 := by
    have : Z * W = comp β S := by
      rw [βα, comp_mul oS, comp_pow oS, comp_X oS]; ring
    rw [this, ← comp_subst oS _ _ β0, ← comp_mul oS, αr, comp_one oS]
  have tS : gT Z W (comp r S) = comp r (Z * W) := by rw [hom_comp T oS, T.mul, tX, tw]
  have M1 : mode 1 (gT Z W φ) = zz := by
    rw [mode_gT hZ hW (rZ 2 two_ne_zero) (rW 2 two_ne_zero)]
    have : mode 1 φ = zz * comp r S := ext_cf fun p => by
      rw [cf_mode]
      rcases p with ⟨_ | a, b⟩
      · rw [cf_X_mul0, if_neg]; simp only; omega
      · rw [cf_X_mul, cf_S]; simp only
        by_cases e : a = b
        · subst e; rw [if_pos (by push_cast; ring), if_pos rfl, hr, coeff_mk]
        · rw [if_neg e, if_neg (by omega)]
    rw [this, T.mul, tX, tS]; linear_combination zz * key
  have M2 : mode (-1) (gT Z W φ) = ww := by
    rw [mode_gT hZ hW (rZ 2 two_ne_zero) (rW 2 two_ne_zero)]
    have : mode (-1) φ = ww * comp r S := ext_cf fun p => by
      rw [cf_mode]
      rcases p with ⟨a, _ | b⟩
      · rw [cf_ww_mul0, if_neg]; simp only; omega
      · rw [cf_ww_mul, cf_S]; simp only
        by_cases e : a = b
        · subst e; rw [if_pos (by push_cast; ring), if_pos rfl, hr, coeff_mk]; exact sφ (a + 1, a)
        · rw [if_neg e, if_neg (by omega)]
    rw [this, T.mul, tw, tS]; linear_combination ww * key
  set ψ := gT Z W φ
  have Fψ : Formal lam f ψ := by
    refine ⟨h.even, h.f0, ord1_iff.mp oψ, ?_, ?_, ?_⟩
    · have := congrArg (fun G => cf G (1, 0)) M1; simp only [cf_mode, cf_XX] at this; simpa using this
    · have := congrArg (fun G => cf G (0, 1)) M2; simp only [cf_mode, cf_ww] at this; simpa using this
    · have := EL_hom T hl f o (fun F => (gT_rot hZ hW hl (rZ _ hl) (rW _ hl) F).symm)
        (fun F => (gT_rot hZ hW (inv_ne_zero hl) (rZ _ (inv_ne_zero hl)) (rW _ (inv_ne_zero hl)) F).symm)
      rw [← this, h.eq]; have := T.sub 0 0; rwa [sub_self, sub_self] at this
  obtain ⟨s1, s2⟩ := real_of_modes hγ hd hf Fψ M1 M2
  refine ⟨ψ, Fψ, s1, s2, ?_, Cv.gT hZ hW (cX.mul cA) (cw.mul cA) cφ⟩
  · have n1 : (-1 : ℂ) ≠ 0 := by norm_num
    refine par_iff.mp ?_
    change rot (-1) (gT Z W φ) = -gT Z W φ
    rw [gT_rot hZ hW n1 (rZ _ n1) (rW _ n1), par_iff.mpr oφ, T.neg]
end Treschev
