import Treschev.Gauge
set_option linter.deprecated false

/-! Normal form of the conjugacy and uniqueness. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-- χ contains no monomials z^{j+1}w^j, z^jw^{j+1} except z and w. -/
def NF (φ : DS) : Prop := ∀ j, 1 ≤ j → cf φ (j + 1, j) = 0 ∧ cf φ (j, j + 1) = 0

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

theorem ozz : Ord 1 zz := fun p hp => by
  have := cf_Xpow 1 p; rw [pow_one] at this
  rw [this, if_neg]; rintro rfl; simp at hp
theorem oww : Ord 1 ww := fun p hp => by
  have := cf_wpow 1 p; rw [pow_one] at this
  rw [this, if_neg]; rintro rfl; simp at hp

theorem gT_zz {Z W : DS} (hZ : Ord 1 Z) (hW : Ord 1 W) : gT Z W zz = Z := by
  have c0 : comp (0 : PowerSeries ℂ) W = 0 := comp_zero hW
  refine (gT_uniq hZ _ fun D => ?_).symm
  rcases Nat.lt_or_ge 1 D with hD | hD
  · rw [TP, sum_eq_single 1 (fun i _ hi => by rw [row_zz, if_neg hi, c0, zero_mul])
      (fun hh => absurd (mem_range.mpr hD) hh), row_zz, if_pos rfl, comp_one hW, one_mul, pow_one, sub_self]
    intro p _; simp
  · refine (hZ.mono hD).sub (Ord.sum _ _ fun i hi => ?_)
    have := mem_range.mp hi
    rw [row_zz, if_neg (by omega), c0, zero_mul]; intro p _; simp
theorem gT_ww {Z W : DS} (hZ : Ord 1 Z) (hW : Ord 1 W) : gT Z W ww = W := by
  have c0 : comp (0 : PowerSeries ℂ) W = 0 := comp_zero hW
  refine (gT_uniq hZ _ fun D => ?_).symm
  rcases D with _ | D
  · exact Ord.zero _
  · rw [TP, sum_eq_single 0 (fun i _ hi => by rw [row_ww, if_neg hi, c0, zero_mul]) (by simp),
      row_ww, if_pos rfl, comp_X hW, pow_zero, mul_one, sub_self]
    intro p _; simp

/-- If G has weight s, then G^n has weight sn. -/
theorem wt_eq {G : DS} {ν : ℂ} {s : ℤ} (hν : ν = 2 ^ s) (h : rot 2 G = K ν * G) (n : ℕ) {p : ℕ × ℕ} (hp : cf (G ^ n) p ≠ 0) :
    (p.1 : ℤ) - p.2 = s * n := by
  have hr := hom_rot (μ := 2) two_ne_zero
  have e : rot 2 (G ^ n) = K (ν ^ n) * G ^ n := by
    clear hp
    induction n with
    | zero => rw [pow_zero, pow_zero, hr.one, K_one, one_mul]
    | succ n ih => rw [pow_succ, hr.mul, ih, h, pow_succ, ← K_mul]; ring
  have := congrArg (fun F => ‖cf F p‖) e
  simp only [cf_rot, cf_K_mul, norm_mul] at this
  have := mul_right_cancel₀ (norm_ne_zero_iff.mpr hp) this
  rw [hν, ← zpow_natCast, ← zpow_mul, norm_zpow, norm_zpow, Complex.norm_two] at this
  exact zpow_right_injective₀ (by norm_num) (by norm_num) this

/-- The substitution of Z, W of weights 1, -1 preserves weights. -/
theorem gT_wt {Z W F : DS} (hW : Ord 1 W) (rZ : rot 2 Z = K 2 * Z) (rW : rot 2 W = K 2⁻¹ * W)
    {s : ℤ} (h : ∀ p : ℕ × ℕ, (p.1 : ℤ) - p.2 = s → cf F p = 0) {p : ℕ × ℕ} (hp : (p.1 : ℤ) - p.2 = s) : cf (gT Z W F) p = 0 := by
  rw [gT, cf_ofCf, TP, cf_sum]
  refine sum_eq_zero fun a _ => ?_
  rw [cf_mul]
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx hy
  rw [cf_comp hW, sum_mul]
  refine sum_eq_zero fun b _ => ?_
  by_contra hh
  have h1 := wt_eq (s := 1) (by simp) rZ a (right_ne_zero_of_mul hh)
  have h2 := wt_eq (s := -1) (by simp) rW b (right_ne_zero_of_mul (left_ne_zero_of_mul hh))
  refine left_ne_zero_of_mul (left_ne_zero_of_mul hh) ?_
  rw [coeff_row]
  exact h (a, b) (by simp only at h1 h2 ⊢; omega)

theorem cf_zw (i : ℕ) (p : ℕ × ℕ) : cf ((zz * ww) ^ i) p = if p = (i, i) then 1 else 0 := by
  induction i generalizing p with
  | zero => rw [pow_zero, cf_one]
  | succ i ih =>
    rw [show (zz * ww) ^ (i + 1) = zz * (ww * (zz * ww) ^ i) by ring]
    rcases p with ⟨_ | j, _ | k⟩
    · rw [cf_X_mul0]; simp
    · rw [cf_X_mul0]; simp
    · rw [cf_X_mul, cf_ww_mul0]; simp
    · rw [cf_X_mul, cf_ww_mul, ih]; simp
theorem ozw : Ord 1 (zz * ww) := (ozz.mul oww).mono (by omega)
theorem cf_diag (c : PowerSeries ℂ) (j : ℕ) : cf (comp c (zz * ww)) (j, j) = coeff j c := by
  rw [cf_comp ozw, sum_eq_single j (fun i _ hi => by rw [cf_zw, if_neg (by simpa using hi.symm), mul_zero])
    (fun hh => absurd (mem_range.mpr (by simp only; omega)) hh), cf_zw, if_pos rfl, mul_one]

/-- The inverse of (z a(zw), w a'(zw)). -/
theorem inv_pair {a a' : PowerSeries ℂ} (h : coeff 0 a = 1) (h' : coeff 0 a' = 1) :
    ∃ α α' : PowerSeries ℂ, zz * comp α (zz * ww) * comp a (zz * comp α (zz * ww) * (ww * comp α' (zz * ww))) = zz ∧
      ww * comp α' (zz * ww) * comp a' (zz * comp α (zz * ww) * (ww * comp α' (zz * ww))) = ww := by
  have u : IsUnit (coeff 1 (X * (a * a'))) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, PowerSeries.coeff_mul]; simp [h, h']
  obtain ⟨b, b0, hb⟩ : ∃ b : PowerSeries ℂ, coeff 0 b = 0 ∧ (X * (a * a')).subst b = X :=
    ⟨_, by simp, subst_substInvOfIsUnit_right _ (by simp) u⟩
  have hs : HasSubst b := HasSubst.of_constantCoeff_zero' (by simpa using b0)
  obtain ⟨c, rfl⟩ := X_dvd_iff.mpr (by simpa using b0)
  rw [subst_mul hs, subst_mul hs, subst_X hs] at hb
  set A := a.subst (X * c) with hA
  set A' := a'.subst (X * c) with hA'
  have e : c * (A * A') = 1 := mul_left_cancel₀ X_ne_zero (by rw [← mul_assoc, hb, mul_one])
  have o := ozw
  have eb : zz * comp (c * A') (zz * ww) * (ww * comp (c * A) (zz * ww)) = comp (X * c) (zz * ww) := by
    rw [show X * c = X * ((c * A') * (c * A)) by linear_combination (-(X * c)) * e, comp_mul o X, comp_mul o (c * A') (c * A), comp_X o]; ring
  refine ⟨c * A', c * A, ?_, ?_⟩
  · rw [eb, ← comp_subst o _ _ b0, mul_assoc, ← comp_mul o, ← hA, show c * A' * A = 1 by linear_combination e, comp_one o, mul_one]
  · rw [eb, ← comp_subst o _ _ b0, mul_assoc, ← comp_mul o, ← hA', show c * A * A' = 1 by linear_combination e, comp_one o, mul_one]

/-- **Lemma 5.2.** A change of variables commuting with all rotations brings χ to the normal form. -/
theorem normal_form {φ : DS} (h : Nrm φ) :
    ∃ T : DS → DS, Hom T ∧ (∀ ν : ℂ, ν ≠ 0 → ∀ F, T (rot ν F) = rot ν (T F)) ∧ Nrm (T φ) ∧ NF (T φ) := by
  let a : PowerSeries ℂ := PowerSeries.mk fun j => cf φ (j + 1, j)
  let a' : PowerSeries ℂ := PowerSeries.mk fun j => cf φ (j, j + 1)
  obtain ⟨α, α', e, e'⟩ := inv_pair (a := a) (a' := a') (by rw [coeff_mk]; exact h.a) (by rw [coeff_mk]; exact h.b)
  have o := ozw
  set Z := zz * comp α (zz * ww) with hZd
  set W := ww * comp α' (zz * ww) with hWd
  have hZ : Ord 1 Z := ozz.mulr _
  have hW : Ord 1 W := oww.mulr _
  have r1 : ∀ ν : ℂ, rot ν zz = K ν * zz := fun ν => ext_cf fun p => by
    have := cf_Xpow 1 p; rw [pow_one] at this
    rw [cf_rot, cf_K_mul, this]; split_ifs with hp
    · rw [hp]; simp
    · simp
  have r2 : ∀ ν : ℂ, rot ν ww = K ν⁻¹ * ww := fun ν => ext_cf fun p => by
    have := cf_wpow 1 p; rw [pow_one] at this
    rw [cf_rot, cf_K_mul, this]; split_ifs with hp
    · rw [hp]; simp
    · simp
  have rt : ∀ ν : ℂ, ν ≠ 0 → rot ν (zz * ww) = zz * ww := fun ν h0 => by
    rw [(hom_rot h0).mul, r1, r2, show K ν * zz * (K ν⁻¹ * ww) = K ν * K ν⁻¹ * (zz * ww) by ring, K_mul, mul_inv_cancel₀ h0, K_one, one_mul]
  have rZ : ∀ ν : ℂ, ν ≠ 0 → rot ν Z = K ν * Z := fun ν h0 => by
    rw [hZd, (hom_rot h0).mul, hom_comp (hom_rot h0) o, rt ν h0, r1, mul_assoc]
  have rW : ∀ ν : ℂ, ν ≠ 0 → rot ν W = K ν⁻¹ * W := fun ν h0 => by
    rw [hWd, (hom_rot h0).mul, hom_comp (hom_rot h0) o, rt ν h0, r2, mul_assoc]
  have hT := hom_gT hZ hW
  have t : ∀ c, gT Z W (comp c (zz * ww)) = comp c (Z * W) := fun c => by
    rw [hom_comp hT o, hT.mul, gT_zz hZ hW, gT_ww hZ hW]
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  have A : ∀ j, cf (gT Z W φ) (j + 1, j) = cf zz (j + 1, j) := fun j => by
    have := gT_wt (F := φ - zz * comp a (zz * ww)) hW (rZ 2 two) (rW 2 two) (s := 1) (fun p hp => by
      obtain ⟨i, k⟩ := p
      obtain rfl : i = k + 1 := by simp only at hp; omega
      rw [cf_sub, cf_X_mul, cf_diag, coeff_mk, sub_self]) (p := (j + 1, j)) (by simp)
    rwa [hT.sub, hT.mul, gT_zz hZ hW, t, e, cf_sub, sub_eq_zero] at this
  have B : ∀ j, cf (gT Z W φ) (j, j + 1) = cf ww (j, j + 1) := fun j => by
    have := gT_wt (F := φ - ww * comp a' (zz * ww)) hW (rZ 2 two) (rW 2 two) (s := -1) (fun p hp => by
      obtain ⟨i, k⟩ := p
      obtain rfl : k = i + 1 := by simp only at hp; omega
      rw [cf_sub, cf_ww_mul, cf_diag, coeff_mk, sub_self]) (p := (j, j + 1)) (by simp)
    rwa [hT.sub, hT.mul, gT_ww hZ hW, t, e', cf_sub, sub_eq_zero] at this
  have cz := fun p => cf_Xpow 1 p
  have cw := fun p => cf_wpow 1 p
  simp only [pow_one] at cz cw
  refine ⟨gT Z W, hT, fun ν h0 F => (gT_rot hZ hW h0 (rZ ν h0) (rW ν h0) F).symm, ⟨hT.ord 1 φ h.o, ?_, ?_⟩, fun j hj => ⟨?_, ?_⟩⟩
  · rw [A 0, cz]; simp
  · rw [B 0, cw]; simp
  · rw [A, cz, if_neg]; simp; omega
  · rw [B, cw, if_neg]; simp; omega

/-- **Proposition 5.3.** A solution in normal form is unique. -/
theorem unique_nf {κ μ : ℂ} {γ τ : ℝ} (μ0 : μ ≠ 0) (hκ : κ * (μ + μ⁻¹) = 1) (hγ : 0 < γ) (hd : Dio (μ * μ) γ τ)
    {q q' : PowerSeries ℂ} {φ φ' : DS} (s : Sol κ μ q φ) (s' : Sol κ μ q' φ') (n : NF φ) (n' : NF φ') : q' = q ∧ φ' = φ := by
  have κ0 : κ ≠ 0 := by rintro rfl; simp at hκ
  have c0 : μ + μ⁻¹ ≠ 0 := by intro h; rw [h, mul_zero] at hκ; exact zero_ne_one hκ
  have m1 : mlt κ (μ * μ) q 1 = 0 := by
    have := E_deg1 (κ := κ) μ0 hκ (s.even 1 (by decide)) s.nrm (p := (1, 0)) rfl
    rw [s.eq, s.nrm.a] at this; simpa using this.symm
  have u1 : ∀ j, cf (φ' - φ) (j + 1, j) = 0 ∧ cf (φ' - φ) (j, j + 1) = 0 := fun j => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [cf_sub, cf_sub, s.nrm.a, s.nrm.b, s'.nrm.a, s'.nrm.b, sub_self]; simp
    · rw [cf_sub, cf_sub, (n j hj).1, (n j hj).2, (n' j hj).1, (n' j hj).2, sub_self]; simp
  have main : ∀ n, 1 ≤ n → Ord n (φ' - φ) ∧ ∀ i < n + 1, coeff i (q' - q) = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨s'.nrm.o.sub s.nrm.o, fun i hi => ?_⟩
      rw [map_sub]
      rcases i with _ | _ | i
      · rw [s.q0, s'.q0, sub_self]
      · rw [s.even 1 (by decide), s'.even 1 (by decide), sub_self]
      · omega
    | succ n hn ih =>
      obtain ⟨ou, dq⟩ := ih
      have lead := fun (p : ℕ × ℕ) (hp : p.1 + p.2 = n) =>
        lead_all (κ := κ) (q := q) (dq := q' - q) μ0 hκ hn s.nrm.o (by rw [add_sub_cancel]; exact s'.nrm) ou dq hp
      simp only [add_sub_cancel, s'.eq, s.eq, cf_zero, zero_add] at lead
      have dn : coeff (n + 1) (q' - q) = 0 := by
        rcases Nat.even_or_odd n with he | ⟨k, hk⟩
        · rw [map_sub, s.even _ he.add_one, s'.even _ he.add_one, sub_self]
        · have := lead (k + 1, k) (by simp only; omega)
          simp only at this
          rw [(u1 k).1, show (((k + 1 : ℕ) : ℤ) - (k : ℤ)) = 1 by push_cast; ring, mul_zero, zero_add, zpow_one, zpow_one] at this
          have b0 : ((n.choose (k + 1) : ℕ) : ℂ) / 2 ^ n ≠ 0 :=
            div_ne_zero (by exact_mod_cast (Nat.choose_pos (by omega)).ne') (by positivity)
          have n0 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
          have := (mul_eq_zero.mp this.symm).resolve_right b0
          have := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (div_ne_zero κ0 two_ne_zero) c0)
          exact (mul_eq_zero.mp this).resolve_right n0
      refine ⟨fun p hp => ?_, fun i hi => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hp with h | h
        · exact ou p h
        · obtain ⟨j, k⟩ := p
          by_cases h1 : j = k + 1
          · rw [h1]; exact (u1 k).1
          by_cases h2 : k = j + 1
          · rw [h2]; exact (u1 j).2
          have := lead (j, k) h
          rw [dn] at this
          have h3 : mlt κ (μ * μ) q ((j : ℤ) - k) * cf (φ' - φ) (j, k) = 0 := by linear_combination -this
          exact (mul_eq_zero.mp h3).resolve_left (mlt_ne hγ hd (mul_ne_zero μ0 μ0) s.q0 m1 (by omega) (by omega))
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact dq i h
        · rw [h]; exact dn
  refine ⟨?_, eq_of_ord fun D => ((main (D + 1) (by omega)).1).mono (by omega)⟩
  ext i
  have := (main (i + 1) (by omega)).2 i (by omega)
  rwa [map_sub, sub_eq_zero] at this

/-- **Uniqueness of q.** -/
theorem q_unique {κ μ : ℂ} {γ τ : ℝ} (μ0 : μ ≠ 0) (hκ : κ * (μ + μ⁻¹) = 1) (hγ : 0 < γ) (hd : Dio (μ * μ) γ τ)
    {q q' : PowerSeries ℂ} {φ φ' : DS} (s : Sol κ μ q φ) (s' : Sol κ μ q' φ') : q' = q := by
  have key : ∀ {q φ}, Sol κ μ q φ → ∃ ψ, Sol κ μ q ψ ∧ NF ψ := fun {q φ} s => by
    obtain ⟨T, hT, r, nT, nf⟩ := normal_form s.nrm
    refine ⟨T φ, ⟨s.even, s.q0, nT, ?_⟩, nf⟩
    rw [← EE_hom hT s.nrm.o (r μ μ0) (r _ (inv_ne_zero μ0)), s.eq]
    simpa using hT.add 0 0
  obtain ⟨ψ, sψ, nψ⟩ := key s
  obtain ⟨ψ', sψ', nψ'⟩ := key s'
  exact (unique_nf μ0 hκ hγ hd sψ sψ' nψ nψ').1

end Treschev
