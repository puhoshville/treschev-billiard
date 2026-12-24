import Treschev.Gauge
import Treschev.Weighted
set_option linter.deprecated false

/-! Convergent double series, their behaviour as the radius tends to 0, and undoing a substitution. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

noncomputable def trd (n : ℕ) (F : DS) : DS := mult (fun p => if p.1 + p.2 < n then 1 else 0) F
theorem trd_le (r : ℝ) (n F) : nm r (trd n F) ≤ nm r F := nm_mult_le r _ _ fun p => by split_ifs <;> simp
theorem trd_ord (n F) : Ord n (F - trd n F) := fun p hp => by
  rw [cf_sub, trd, cf_mult, if_pos hp, one_mul, sub_self]
theorem trd_congr {n} {F G : DS} (h : Ord n (F - G)) : trd n F = trd n G := ext_cf fun p => by
  simp only [trd, cf_mult]; split_ifs with hp
  · have := h p hp; rw [cf_sub, sub_eq_zero] at this; rw [this]
  · simp
theorem nm_of_trd (r : ℝ) (F : DS) (c : ℝ≥0∞) (h : ∀ n, nm r (trd n F) ≤ c) : nm r F ≤ c := by
  refine nm_of_tr r F c fun M => ?_
  have : tr M F = tr M (trd (2 * M) F) := ext_cf fun p => by
    simp only [tr, cf_ofCf, trd, cf_mult]
    split_ifs with h1 h2
    · simp
    · omega
    · rfl
  rw [this]; exact (tr_le r _ _).trans (h _)

/-- Approximations to the solution of ζ = m - Σ_{N≥2} u_N ζ^N. -/
noncomputable def ap (m : DS) (u : ℕ → ℂ) : ℕ → DS
  | 0 => 0
  | D + 1 => m - ∑ N ∈ range D, sc (u (N + 2)) (ap m u D ^ (N + 2))
theorem ap_ord (hm : Ord 1 m) (D : ℕ) : Ord 1 (ap m u D) := by
  induction D with
  | zero => intro p _; simp [ap]
  | succ D ih =>
    exact hm.sub (Ord.sum _ _ fun N _ => ((ih.pow (N + 2)).mono (by omega)).sc _)
theorem ap_step (hm : Ord 1 m) (D : ℕ) : Ord (D + 1) (ap m u (D + 1) - ap m u D) := by
  induction D with
  | zero => simpa [ap] using hm
  | succ D ih =>
    have : ap m u (D + 1 + 1) - ap m u (D + 1) =
        ∑ N ∈ range D, sc (u (N + 2)) (ap m u D ^ (N + 2) - ap m u (D + 1) ^ (N + 2)) -
          sc (u (D + 2)) (ap m u (D + 1) ^ (D + 2)) := by
      have h1 : ap m u (D + 1 + 1) = m - ∑ N ∈ range (D + 1), sc (u (N + 2)) (ap m u (D + 1) ^ (N + 2)) := rfl
      have h2 : ap m u (D + 1) = m - ∑ N ∈ range D, sc (u (N + 2)) (ap m u D ^ (N + 2)) := rfl
      have h3 : ∑ N ∈ range D, sc (u (N + 2)) (ap m u D ^ (N + 2)) = m - ap m u (D + 1) := by
        rw [h2]; ring
      have e : ∀ N, sc (u (N + 2)) (ap m u D ^ (N + 2) - ap m u (D + 1) ^ (N + 2)) =
        sc (u (N + 2)) (ap m u D ^ (N + 2)) - sc (u (N + 2)) (ap m u (D + 1) ^ (N + 2)) := fun N => by
          unfold sc; ring
      simp only [e, sum_sub_distrib]
      rw [h1, sum_range_succ, h3]; ring
    rw [this]
    refine Ord.sub (Ord.sum _ _ fun N _ => ?_) ((((ap_ord hm _).pow _).mono (by omega)).sc _)
    have flip : Ord (D + 1) (ap m u D - ap m u (D + 1)) := fun p hp => by
      have := ih p hp; simp only [cf_sub] at this ⊢; rw [← neg_sub, this, neg_zero]
    exact ((Ord.pow_sub (ap_ord hm _) (ap_ord hm _) flip (N + 1)).mono (by omega)).sc _
/-- The solution. -/
noncomputable def zeta (m : DS) (u : ℕ → ℂ) : DS := ofCf fun p => cf (ap m u (p.1 + p.2)) p
theorem zeta_ap (hm : Ord 1 m) (D : ℕ) : Ord (D + 1) (zeta m u - ap m u D) := fun p hp => by
  simp only [cf_sub, zeta, cf_ofCf]
  obtain ⟨k, rfl⟩ : ∃ k, D = p.1 + p.2 + k := ⟨D - (p.1 + p.2), by omega⟩
  clear hp
  induction k with
  | zero => simp
  | succ k ih =>
    have := ap_step (u := u) hm (p.1 + p.2 + k) p (by omega)
    rw [cf_sub] at this
    rw [← add_assoc, ← sub_add_sub_cancel _ (cf (ap m u (p.1 + p.2 + k)) p), ih, zero_add, ← neg_sub, this, neg_zero]
theorem zeta_ord (hm : Ord 1 m) : Ord 1 (zeta m u) := fun p hp => by
  have := zeta_ap (u := u) hm 0 p hp; simpa [ap] using this
/-- ζ solves ζ + Σ_{N≥2} u_N ζ^N = m, i.e. v(ζ) = m. The sum is finite in each degree. -/
theorem zeta_eq (hm : Ord 1 m) (D : ℕ) :
    Ord (D + 2) (zeta m u + ∑ N ∈ range D, sc (u (N + 2)) (zeta m u ^ (N + 2)) - m) := by
  have a := zeta_ap (u := u) hm (D + 1)
  have b := zeta_ap (u := u) hm D
  have : zeta m u + ∑ N ∈ range D, sc (u (N + 2)) (zeta m u ^ (N + 2)) - m =
      (zeta m u - ap m u (D + 1)) +
        ∑ N ∈ range D, sc (u (N + 2)) (zeta m u ^ (N + 2) - ap m u D ^ (N + 2)) := by
    have e : ∀ N, sc (u (N + 2)) (zeta m u ^ (N + 2) - ap m u D ^ (N + 2)) =
      sc (u (N + 2)) (zeta m u ^ (N + 2)) - sc (u (N + 2)) (ap m u D ^ (N + 2)) := fun N => by unfold sc; ring
    simp only [e, sum_sub_distrib, ap]; ring
  rw [this]
  exact a.add (Ord.sum _ _ fun N _ =>
    ((Ord.pow_sub (zeta_ord hm) (ap_ord hm _) b (N + 1)).mono (by omega)).sc _)

/-- F converges on some polydisc. -/
def Cv (F : DS) : Prop := ∃ r : ℝ, 0 < r ∧ nm r F ≠ ⊤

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

theorem nm_X (r : ℝ) : nm r zz = ENNReal.ofReal r := by
  have c := cf_Xpow 1
  rw [pow_one] at c
  unfold nm
  rw [tsum_eq_single (1, 0) (fun p hp => by rw [c, if_neg hp]; simp), c]; simp
theorem cv_X : Cv zz := ⟨1, one_pos, by rw [nm_X]; exact ENNReal.ofReal_ne_top⟩
theorem cv_ww : Cv ww := by
  have : ww = sw zz := ext_cf fun p => by
    have a := cf_wpow 1 p; have b := cf_Xpow 1 p.swap
    rw [pow_one] at a b; rw [cf_sw, a, b]
    rcases p with ⟨x, y⟩; simp [and_comm]
  rw [this]; exact cv_X.sw

theorem nm_pow_le (r : ℝ) (G : DS) (i : ℕ) : nm r (G ^ i) ≤ nm r G ^ i := by
  induction i with
  | zero => rw [pow_zero, pow_zero, ← K_one, nm_K]; simp
  | succ i ih => rw [pow_succ, pow_succ]; exact (nm_mul r _ _).trans (mul_le_mul' ih le_rfl)
theorem comp_le {r y : ℝ} (c : PowerSeries ℂ) {G : DS} (o : Ord 1 G) (h : nm r G ≤ ENNReal.ofReal y) : nm r (comp c G) ≤ n1 y c :=
  (comp_norm o r c).trans (ENNReal.tsum_le_tsum fun i => mul_le_mul' le_rfl ((nm_pow_le r G i).trans (pow_le_pow_left' h i)))

theorem Cv.comp {c : PowerSeries ℂ} {G : DS} (hc : Cv (emb c)) (hG : Cv G) (o : Ord 1 G) : Cv (comp c G) := by
  obtain ⟨y, hy, f⟩ := hc
  obtain ⟨r, L, hr, hL, b⟩ := hG.low o
  have s0 : 0 < min r (y / (L + 1)) := lt_min hr (by positivity)
  refine ⟨min r (y / (L + 1)), s0, ne_top_of_le_ne_top f ?_⟩
  rw [← n1_emb]
  refine comp_le c o ((b _ s0 (min_le_left _ _)).trans (ENNReal.ofReal_le_ofReal ?_))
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

/-! ### Inverting v = x + O(x²) -/
theorem zeta_bd {v : PowerSeries ℂ} {m ζ : DS} {r M : ℝ} (hM : 0 ≤ M) (v0 : coeff 0 v = 0) (v1 : coeff 1 v = 1) (oz : Ord 1 ζ)
    (h : comp v ζ = m) (hm : nm r m ≤ ENNReal.ofReal M) (hW : n1 (2 * M) (v - X) ≤ ENNReal.ofReal M) :
    nm r ζ ≤ ENNReal.ofReal (2 * M) := by
  set W := v - X with hWd
  have W0 : coeff 0 W = 0 := by rw [hWd, map_sub, v0]; simp
  have W1 : coeff 0 (dd W) = 0 := by rw [coeff_dd, hWd, map_sub, zero_add, v1]; simp
  have eq : comp W ζ = m - ζ := by
    have : comp (W + X) ζ = comp W ζ + ζ := by rw [comp_add oz, comp_X oz]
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
    refine (trd_le r _ _).trans ((nm_sub r _ _).trans ((add_le_add hm ((comp_le W ot ih).trans hW)).trans ?_))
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

theorem emb_comp (a : PowerSeries ℂ) : emb a = comp a zz :=
  congrFun (PowerSeries.coe_substAlgHom (HasSubst.X (0 : Fin 2))) a

theorem ord_X : Ord 1 zz := fun p hp => by
  have := cf_Xpow 1 p; rw [pow_one] at this
  rw [this, if_neg]; rintro rfl; simp at hp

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

end Treschev
