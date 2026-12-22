import Treschev.Gauge
import Treschev.NextStep
set_option linter.deprecated false

/-! Convergent double series, their behaviour as the radius tends to 0, and undoing a substitution. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-- F converges on some polydisc. -/
def Cv (F : DS) : Prop := ∃ r : ℝ, 0 < r ∧ nm r F ≠ ⊤

theorem scale {s r : ℝ} (hs : 0 ≤ s) (h : s ≤ r) (hr : 0 < r) {k n : ℕ} (hk : k ≤ n) :
    ENNReal.ofReal s ^ n ≤ ENNReal.ofReal ((s / r) ^ k) * ENNReal.ofReal r ^ n := by
  rw [← ENNReal.ofReal_pow hs, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc s ^ n = (s / r) ^ n * r ^ n := by rw [div_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ h hr.le) hk) (by positivity)

theorem nm_low {k : ℕ} {F : DS} {s r : ℝ} (o : Ord k F) (hs : 0 ≤ s) (h : s ≤ r) (hr : 0 < r) :
    nm s F ≤ ENNReal.ofReal ((s / r) ^ k) * nm r F := by
  unfold nm; rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  by_cases hp : p.1 + p.2 < k
  · rw [o p hp]; simp
  · rw [mul_left_comm]; exact mul_le_mul' le_rfl (scale hs h hr (by omega))

theorem Cv.low {k : ℕ} {F : DS} (h : Cv F) (o : Ord k F) :
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧ ∀ s, 0 < s → s ≤ r → nm s F ≤ ENNReal.ofReal (L * s ^ k) := by
  obtain ⟨r, hr, hf⟩ := h
  refine ⟨r, (nm r F).toReal / r ^ k, hr, by positivity, fun s h0 hs => (nm_low o h0.le hs hr).trans ?_⟩
  conv_lhs => rw [← ENNReal.ofReal_toReal hf]
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq (congrArg _ ?_)
  rw [div_pow]; ring

/-- "for all small radii s and all t ≥ L s" -/
def Evs (P : ℝ → ℝ → Prop) : Prop := ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧ ∀ s, 0 < s → s ≤ r → ∀ t, L * s ≤ t → P s t
theorem Evs.and {P Q} (h : Evs P) (h' : Evs Q) : Evs fun s t => P s t ∧ Q s t := by
  obtain ⟨r, L, hr, hL, a⟩ := h
  obtain ⟨r', L', hr', hL', b⟩ := h'
  exact ⟨min r r', max L L', lt_min hr hr', le_max_of_le_left hL, fun s h0 hs t ht =>
    ⟨a s h0 (hs.trans (min_le_left _ _)) t ((mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le).trans ht),
     b s h0 (hs.trans (min_le_right _ _)) t ((mul_le_mul_of_nonneg_right (le_max_right _ _) h0.le).trans ht)⟩⟩
theorem Cv.evs {F : DS} (h : Cv F) (o : Ord 1 F) : Evs fun s t => nm s F ≤ ENNReal.ofReal t := by
  obtain ⟨r, L, hr, hL, a⟩ := h.low o
  exact ⟨r, L, hr, hL, fun s h0 hs t ht => (a s h0 hs).trans (ENNReal.ofReal_le_ofReal (by rwa [pow_one]))⟩

theorem Cv.at {F : DS} {r s : ℝ} (h : nm r F ≠ ⊤) (hs : s ≤ r) : nm s F ≠ ⊤ := ne_top_of_le_ne_top h (nm_mono r hs F)
theorem Cv.add {F G : DS} (h : Cv F) (h' : Cv G) : Cv (F + G) := by
  obtain ⟨r, hr, a⟩ := h; obtain ⟨r', hr', b⟩ := h'
  exact ⟨min r r', lt_min hr hr', ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨Cv.at a (min_le_left _ _), Cv.at b (min_le_right _ _)⟩) (nm_add _ _ _)⟩
theorem Cv.mul {F G : DS} (h : Cv F) (h' : Cv G) : Cv (F * G) := by
  obtain ⟨r, hr, a⟩ := h; obtain ⟨r', hr', b⟩ := h'
  exact ⟨min r r', lt_min hr hr', ne_top_of_le_ne_top (ENNReal.mul_ne_top (Cv.at a (min_le_left _ _)) (Cv.at b (min_le_right _ _))) (nm_mul _ _ _)⟩
theorem cv_K (c : ℂ) : Cv (K c) := ⟨1, one_pos, by rw [nm_K]; exact enorm_ne_top⟩
theorem cv_one : Cv 1 := by rw [← K_one]; exact cv_K 1
theorem Cv.neg {F : DS} (h : Cv F) : Cv (-F) := by obtain ⟨r, hr, a⟩ := h; exact ⟨r, hr, by rwa [nm_neg]⟩
theorem Cv.sub {F G : DS} (h : Cv F) (h' : Cv G) : Cv (F - G) := by rw [sub_eq_add_neg]; exact h.add h'.neg
theorem Cv.pow {F : DS} (h : Cv F) (n : ℕ) : Cv (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact cv_one
  | succ n ih => rw [pow_succ]; exact ih.mul h
theorem Cv.rot {F : DS} (h : Cv F) {ν : ℂ} (hν : ‖ν‖ = 1) : Cv (rot ν F) := by
  obtain ⟨r, hr, a⟩ := h; exact ⟨r, hr, ne_top_of_le_ne_top a (nm_rot r hν F)⟩
theorem Cv.sw {F : DS} (h : Cv F) : Cv (sw F) := by obtain ⟨r, hr, a⟩ := h; exact ⟨r, hr, by rwa [nm_sw]⟩
theorem Cv.dz {F : DS} (h : Cv F) : Cv (dz F) := by
  obtain ⟨r, hr, a⟩ := h
  exact ⟨r * Real.exp (-1), by positivity, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top a) (dz_bound r F 1 hr one_pos le_rfl)⟩
theorem Cv.dw {F : DS} (h : Cv F) : Cv (dw F) := by
  have : Treschev.dw F = Treschev.sw (Treschev.dz (Treschev.sw F)) := by rw [dz_sw, sw_sw, sw_sw]
  rw [this]; exact h.sw.dz.sw

theorem cf_Xpow (i : ℕ) (p : ℕ × ℕ) : cf ((X : DS) ^ i) p = if p = (i, 0) then 1 else 0 := by
  rcases p with ⟨a, b⟩
  by_cases h : a = i <;> by_cases h' : b = 0 <;> simp [cf, PowerSeries.coeff_X_pow, PowerSeries.coeff_one, h, h']
theorem cf_wpow (i : ℕ) (p : ℕ × ℕ) : cf (ww ^ i) p = if p = (0, i) then 1 else 0 := by
  rcases p with ⟨a, b⟩
  rw [ww, ← map_pow, cf, PowerSeries.coeff_C]
  by_cases h : a = 0
  · by_cases h' : b = i <;> simp [PowerSeries.coeff_X_pow, h, h']
  · simp [h]
theorem nm_X (r : ℝ) : nm r (X : DS) = ENNReal.ofReal r := by
  have c := cf_Xpow 1
  rw [pow_one] at c
  unfold nm
  rw [tsum_eq_single (1, 0) (fun p hp => by rw [c, if_neg hp]; simp), c]; simp
theorem cv_X : Cv (X : DS) := ⟨1, one_pos, by rw [nm_X]; exact ENNReal.ofReal_ne_top⟩
theorem cv_ww : Cv ww := by
  have : ww = sw (X : DS) := ext_cf fun p => by
    have a := cf_wpow 1 p; have b := cf_Xpow 1 p.swap
    rw [pow_one] at a b; rw [cf_sw, a, b]
    rcases p with ⟨x, y⟩; simp [and_comm]
  rw [this]; exact cv_X.sw

theorem nm_pow_le (r : ℝ) (G : DS) (i : ℕ) : nm r (G ^ i) ≤ nm r G ^ i := by
  induction i with
  | zero => rw [pow_zero, pow_zero, ← K_one, nm_K]; simp
  | succ i ih => rw [pow_succ, pow_succ]; exact (nm_mul r _ _).trans (mul_le_mul' ih le_rfl)
theorem comp_le {r y : ℝ} (c : PowerSeries ℂ) {G : DS} (h : nm r G ≤ ENNReal.ofReal y) : nm r (comp c G) ≤ n1 y c :=
  (comp_norm r c G).trans (ENNReal.tsum_le_tsum fun i => mul_le_mul' le_rfl ((nm_pow_le r G i).trans (pow_le_pow_left' h i)))

theorem Cv.comp {c : PowerSeries ℂ} {G : DS} (hc : Cv (emb c)) (hG : Cv G) (o : Ord 1 G) : Cv (comp c G) := by
  obtain ⟨y, hy, f⟩ := hc
  obtain ⟨r, L, hr, hL, b⟩ := hG.low o
  have s0 : 0 < min r (y / (L + 1)) := lt_min hr (by positivity)
  refine ⟨min r (y / (L + 1)), s0, ne_top_of_le_ne_top f ?_⟩
  rw [← n1_emb]
  refine comp_le c ((b _ s0 (min_le_left _ _)).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [pow_one]
  calc L * min r (y / (L + 1)) ≤ L * (y / (L + 1)) := by gcongr; exact min_le_right _ _
    _ ≤ (L + 1) * (y / (L + 1)) := by gcongr; linarith
    _ = y := by field_simp

theorem cv_exp {c : PowerSeries ℂ} (h : ∀ i, ‖coeff i c‖ ≤ 1 / i.factorial) : Cv (emb c) := by
  refine ⟨1, one_pos, ?_⟩
  rw [← n1_emb]
  have s : Summable fun i : ℕ => (1 : ℝ) / i.factorial := by simpa using Real.summable_pow_div_factorial 1
  refine ne_top_of_le_ne_top s.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun i => ?_)
  rw [ENNReal.ofReal_one, one_pow, mul_one, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h i)

theorem Cv.wz {F : DS} (h : Cv F) : Evs fun s t => Treschev.wz s F ≤ ENNReal.ofReal t := by
  obtain ⟨r, hr, a⟩ := h
  have f : Treschev.wz (r * Real.exp (-1)) F ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top a) (wz_nm hr one_pos le_rfl F)
  set r1 := r * Real.exp (-1)
  have r10 : 0 < r1 := by positivity
  refine ⟨r1, (Treschev.wz r1 F).toReal / r1, r10, by positivity, fun s h0 hs t ht => ?_⟩
  have : Treschev.wz s F ≤ ENNReal.ofReal (s / r1) * Treschev.wz r1 F := by
    unfold Treschev.wz; rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun N => ?_
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    calc s ^ (N + 1) * ((N : ℝ) + 3) ^ 3 = s / r1 * (s ^ N * r1 * ((N : ℝ) + 3) ^ 3) := by rw [pow_succ]; field_simp
      _ ≤ s / r1 * (r1 ^ N * r1 * ((N : ℝ) + 3) ^ 3) := by gcongr
      _ = _ := by rw [pow_succ r1 N]
  refine this.trans ?_
  conv_lhs => rw [← ENNReal.ofReal_toReal f]
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by ring)) ht)
theorem Cv.we {F : DS} (h : Cv F) : Evs fun s t => Treschev.we s F ≤ ENNReal.ofReal t := by
  obtain ⟨r, hr, a⟩ := h
  have f : Treschev.we (r * Real.exp (-1)) F ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top a) (we_nm hr one_pos le_rfl F)
  set r1 := r * Real.exp (-1)
  have r10 : 0 < r1 := by positivity
  refine ⟨r1, (Treschev.we r1 F).toReal / r1, r10, by positivity, fun s h0 hs t ht => ?_⟩
  have : Treschev.we s F ≤ ENNReal.ofReal (s / r1) * Treschev.we r1 F := by
    unfold Treschev.we; rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun N => ?_
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    calc s ^ (N + 1) * ((N : ℝ) + 2) ^ 3 = s / r1 * (s ^ N * r1 * ((N : ℝ) + 2) ^ 3) := by rw [pow_succ]; field_simp
      _ ≤ s / r1 * (r1 ^ N * r1 * ((N : ℝ) + 2) ^ 3) := by gcongr
      _ = _ := by rw [pow_succ r1 N]
  refine this.trans ?_
  conv_lhs => rw [← ENNReal.ofReal_toReal f]
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by ring)) ht)

/-! ### Inverting v = x + O(x²) -/
theorem zeta_bd {v : PowerSeries ℂ} {m ζ : DS} {r M : ℝ} (hM : 0 ≤ M) (v0 : coeff 0 v = 0) (v1 : coeff 1 v = 1) (oz : Ord 1 ζ)
    (h : comp v ζ = m) (hm : nm r m ≤ ENNReal.ofReal M) (hW : n1 (2 * M) (v - X) ≤ ENNReal.ofReal M) :
    nm r ζ ≤ ENNReal.ofReal (2 * M) := by
  set W := v - X with hWd
  have W0 : coeff 0 W = 0 := by rw [hWd, map_sub, v0]; simp
  have W1 : coeff 0 (dd W) = 0 := by rw [coeff_dd, hWd, map_sub, zero_add, v1]; simp
  have eq : comp W ζ = m - ζ := by
    have : comp (W + X) ζ = comp W ζ + ζ := by rw [comp_add, comp_X oz]
    rw [← h, show v = W + X by rw [hWd]; ring, this]; ring
  refine nm_of_trd r ζ _ fun n => ?_
  induction n with
  | zero =>
    have : trd 0 ζ = 0 := ext_cf fun p => by simp [trd]
    rw [this]; simp [nm]
  | succ n ih =>
    have ot : Ord 1 (trd n ζ) := oz.mult _
    have o : Ord (n + 1) (comp W ζ - comp W (trd n ζ)) := by
      rcases n with _ | n
      · exact (comp_ord oz W W0).sub (comp_ord ot W W0)
      · have l := lin_quad (c := W) (by omega) ot (trd_ord (n + 1) ζ)
        rw [add_sub_cancel] at l
        have l2 := ((comp_ord ot (dd W) W1).mul (trd_ord (n + 1) ζ)).mono (show n + 1 + 1 ≤ 1 + (n + 1) by omega)
        have := l.add l2; rwa [sub_add_cancel] at this
    have e : trd (n + 1) ζ = trd (n + 1) (m - comp W (trd n ζ)) := trd_congr (by
      have := o.symm; rw [eq] at this; convert this using 1; ring)
    rw [e]
    refine (trd_le r _ _).trans ((nm_sub r _ _).trans ((add_le_add hm ((comp_le W ih).trans hW)).trans ?_))
    rw [← ENNReal.ofReal_add hM hM]; exact ENNReal.ofReal_le_ofReal (by linarith)

theorem zeta_sol {v : PowerSeries ℂ} {m : DS} (v0 : coeff 0 v = 0) (v1 : coeff 1 v = 1) (om : Ord 1 m) :
    ∃ ζ, Ord 1 ζ ∧ comp v ζ = m := by
  have zord : Ord 1 (zeta m fun N => coeff N v) := zeta_ord om
  refine ⟨_, zord, eq_of_ord fun D => ?_⟩
  have a := (comp_part zord v (D + 2)).mono (show D ≤ D + 2 by omega)
  have b := (zeta_eq (u := fun N => coeff N v) om D).mono (show D ≤ D + 2 by omega)
  refine a.trans ?_
  have : part (D + 2) v (zeta m fun N => coeff N v) = (zeta m fun N => coeff N v) + ∑ N ∈ range D,
      sc (coeff (N + 2) v) ((zeta m fun N => coeff N v) ^ (N + 2)) := by
    rw [part, sum_range_succ', sum_range_succ', v0, v1, K_one, show K (0 : ℂ) = 0 by simp [K]]
    rw [zero_mul, add_zero, one_mul, zero_add, pow_one, add_comm]
    congr 1
  rw [this]; exact b

theorem emb_comp (a : PowerSeries ℂ) : emb a = comp a (X : DS) := ext_cf fun p => by
  rw [cf_emb, comp, cf_ofCf]
  simp only [cf_Xpow]
  split_ifs with h
  · rw [sum_eq_single p.1 (fun b _ hb => by rw [if_neg (by rintro rfl; exact hb rfl), mul_zero])
      (fun hh => absurd (mem_range.mpr (by omega)) hh), if_pos (show p = (p.1, 0) from Prod.ext rfl h), mul_one]
  · exact (sum_eq_zero fun b _ => by rw [if_neg (by rintro rfl; exact h rfl), mul_zero]).symm

theorem ord_X : Ord 1 (X : DS) := fun p hp => by
  have := cf_Xpow 1 p; rw [pow_one] at this
  rw [this, if_neg]; rintro rfl; simp at hp

theorem n1_int {ρ : ℝ} (hρ : 0 ≤ ρ) {v : PowerSeries ℂ} (v0 : coeff 0 v = 0) (v1 : coeff 1 v = 1) :
    n1 ρ (v - X) ≤ ENNReal.ofReal ρ * n1 ρ (dd v - 1) := by
  unfold n1
  rw [tsum_eq_zero_add' ENNReal.summable, ← ENNReal.tsum_mul_left, map_sub, v0]
  simp only [PowerSeries.coeff_zero_X, sub_self, enorm_zero, zero_mul, zero_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [show ∀ A : ℝ≥0∞, A * ENNReal.ofReal ρ ^ (i + 1) = ENNReal.ofReal ρ * (A * ENNReal.ofReal ρ ^ i) from fun A => by rw [pow_succ]; ring]
  refine mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)
  rw [map_sub, map_sub, coeff_dd]
  rcases i with _ | i
  · rw [zero_add, v1]; simp
  · rw [PowerSeries.coeff_X, if_neg (by omega), PowerSeries.coeff_one, if_neg (by omega), sub_zero, sub_zero, enorm_mul]
    refine le_mul_of_one_le_right' ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (((i + 1 : ℕ) : ℂ) + 1) = ((i + 2 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    exact_mod_cast (by omega : 1 ≤ i + 2)

/-- A bound on a∘v gives a bound on a on half the radius. -/
theorem unsubst {ρ : ℝ} (hρ : 0 < ρ) {v : PowerSeries ℂ} (v0 : coeff 0 v = 0) (v1 : coeff 1 v = 1)
    (hv : n1 ρ (dd v - 1) ≤ ENNReal.ofReal (1 / 2)) (a : PowerSeries ℂ) : n1 (ρ / 2) a ≤ n1 ρ (PowerSeries.subst v a) := by
  obtain ⟨ζ, oz, h⟩ := zeta_sol v0 v1 ord_X
  have nz : nm (ρ / 2) ζ ≤ ENNReal.ofReal (2 * (ρ / 2)) := by
    refine zeta_bd (by positivity) v0 v1 oz h (le_of_eq (nm_X _)) ?_
    rw [show 2 * (ρ / 2) = ρ by ring]
    refine (n1_int hρ.le v0 v1).trans ((mul_le_mul' le_rfl hv).trans ?_)
    rw [← ENNReal.ofReal_mul hρ.le]; exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [show 2 * (ρ / 2) = ρ by ring] at nz
  rw [n1_emb, emb_comp, ← h, ← comp_subst oz a v v0]
  exact comp_le _ nz

theorem cv_zeta {v : PowerSeries ℂ} {m ζ : DS} (v0 : coeff 0 v = 0) (v1 : coeff 1 v = 1) (om : Ord 1 m) (oz : Ord 1 ζ)
    (h : comp v ζ = m) (cv : Cv (emb v)) (cm : Cv m) : Cv ζ := by
  have oW : Ord 2 (emb (v - X)) := fun p hp => by
    rw [cf_emb]; split_ifs with h0
    · have : p.1 = 0 ∨ p.1 = 1 := by omega
      rcases this with e | e
      · rw [e, map_sub, v0]; simp
      · rw [e, map_sub, v1]; simp
    · rfl
  have cW : Cv (emb (v - X)) := by
    rw [map_sub, emb_comp X, comp_X ord_X]; exact cv.sub cv_X
  obtain ⟨r1, P, hr1, hP, a⟩ := cm.low om
  obtain ⟨r2, L, hr2, hL, b⟩ := cW.low oW
  set Q := P + 1
  have Q0 : 0 < Q := by positivity
  set s := min r1 (min (r2 / (2 * Q)) (1 / (4 * L * Q + 1)))
  have s0 : 0 < s := lt_min hr1 (lt_min (by positivity) (by positivity))
  have s1 : s ≤ r1 := min_le_left _ _
  have s2 : 2 * (Q * s) ≤ r2 := by
    have : s ≤ r2 / (2 * Q) := (min_le_right _ _).trans (min_le_left _ _)
    calc 2 * (Q * s) ≤ 2 * (Q * (r2 / (2 * Q))) := by gcongr
      _ = r2 := by field_simp
  have s3 : 4 * L * Q * s ≤ 1 := by
    have : s ≤ 1 / (4 * L * Q + 1) := (min_le_right _ _).trans (min_le_right _ _)
    calc 4 * L * Q * s ≤ (4 * L * Q + 1) * s := by gcongr; linarith
      _ ≤ (4 * L * Q + 1) * (1 / (4 * L * Q + 1)) := by gcongr
      _ = 1 := by field_simp
  refine ⟨s, s0, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (zeta_bd (M := Q * s) (by positivity) v0 v1 oz h
    ((a s s0 s1).trans (ENNReal.ofReal_le_ofReal ?_)) ?_)⟩
  · rw [pow_one]; gcongr; exact (lt_add_one P).le
  · rw [n1_emb]
    refine (b _ (by positivity) s2).trans (ENNReal.ofReal_le_ofReal ?_)
    calc L * (2 * (Q * s)) ^ 2 = (4 * L * Q * s) * (Q * s) := by ring
      _ ≤ 1 * (Q * s) := by gcongr
      _ = _ := one_mul _

theorem v1_of_phi {θ : ℝ} {φ : DS} (hθ : Real.cos (θ / 2) ≠ 0) (hs : Sym φ) (h10 : cf φ (1, 0) = 1) : coeff 1 (vS φ θ) = 1 := by
  have c0 : ((Real.cos (θ / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hθ
  have h01 : cf φ (0, 1) = 1 := by rw [← h10]; exact hs (1, 0)
  rw [vS, coeff_mk]
  have : antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} := by decide
  rw [this, sum_pair (by decide)]
  simp only [mS, cf_ofCf, h10, h01]
  rw [show (((0 : ℕ) : ℝ) - (1 : ℕ)) * (θ / 2) = -(θ / 2) by push_cast; ring, Real.cos_neg,
    show (((1 : ℕ) : ℝ) - (0 : ℕ)) * (θ / 2) = θ / 2 by push_cast; ring]
  field_simp; norm_num

end Treschev
