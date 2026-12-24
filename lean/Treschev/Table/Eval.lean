import Treschev.Germ
set_option linter.deprecated false

/-! # From series to functions

`pe c x = ∑ c_i x^i` and `ev F (z,w) = ∑ F_{jk} z^j w^k`. Inside the domain of absolute convergence evaluation respects all the
operations that occur in the conjugacy equation, and the sums are analytic functions. -/
open Finset PowerSeries
open scoped ENNReal Topology
namespace Treschev

noncomputable def pe (c : PowerSeries ℂ) (x : ℂ) : ℂ := ∑' i, coeff i c * x ^ i
noncomputable def ev (F : DS) (x : ℂ × ℂ) : ℂ := ∑' p : ℕ × ℕ, cf F p * (x.1 ^ p.1 * x.2 ^ p.2)

variable {r : ℝ} {F G : DS} {x : ℂ × ℂ}

theorem nm_summable (h : nm r F ≠ ⊤) (hr : 0 ≤ r) : Summable fun p : ℕ × ℕ => ‖cf F p‖ * r ^ (p.1 + p.2) := by
  refine (ENNReal.summable_toReal h).congr fun p => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, toReal_enorm]

theorem mon_le (hx : ‖x‖ ≤ r) (p : ℕ × ℕ) : ‖x.1 ^ p.1 * x.2 ^ p.2‖ ≤ r ^ (p.1 + p.2) := by
  rw [norm_mul, norm_pow, norm_pow, pow_add]
  have a := (norm_fst_le x).trans hx
  have b := (norm_snd_le x).trans hx
  have := (norm_nonneg _).trans a
  gcongr

theorem ev_norm (h : nm r F ≠ ⊤) (hx : ‖x‖ ≤ r) : Summable fun p : ℕ × ℕ => ‖cf F p * (x.1 ^ p.1 * x.2 ^ p.2)‖ :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (mon_le hx p) (norm_nonneg _))
    (nm_summable h ((norm_nonneg _).trans hx))
theorem ev_sm (h : nm r F ≠ ⊤) (hx : ‖x‖ ≤ r) : Summable fun p : ℕ × ℕ => cf F p * (x.1 ^ p.1 * x.2 ^ p.2) := (ev_norm h hx).of_norm

theorem ev_add (hF : nm r F ≠ ⊤) (hG : nm r G ≠ ⊤) (hx : ‖x‖ ≤ r) : ev (F + G) x = ev F x + ev G x := by
  rw [ev, ev, ev, ← (ev_sm hF hx).tsum_add (ev_sm hG hx)]
  exact tsum_congr fun p => by rw [cf_add, add_mul]
theorem ev_sub (hF : nm r F ≠ ⊤) (hG : nm r G ≠ ⊤) (hx : ‖x‖ ≤ r) : ev (F - G) x = ev F x - ev G x := by
  rw [ev, ev, ev, ← (ev_sm hF hx).tsum_sub (ev_sm hG hx)]
  exact tsum_congr fun p => by rw [cf_sub, sub_mul]
theorem ev_K (c : ℂ) (x) : ev (K c) x = c := by
  rw [ev, tsum_eq_single (0, 0) fun p hp => by rw [cf_K, if_neg hp, zero_mul]]
  rw [cf_K, if_pos rfl]; simp
theorem ev_K_mul (c : ℂ) (F) (x) : ev (K c * F) x = c * ev F x := by
  rw [ev, ev, ← tsum_mul_left]; exact tsum_congr fun p => by rw [cf_K_mul, mul_assoc]
theorem ev_zero (x) : ev 0 x = 0 := by rw [ev]; simp
theorem ev_rot {lam : ℂ} (h : lam ≠ 0) (F) (x : ℂ × ℂ) : ev (rot lam F) x = ev F (lam * x.1, lam⁻¹ * x.2) := by
  rw [ev, ev]; refine tsum_congr fun p => ?_
  rw [cf_rot, zpow_sub₀ h, zpow_natCast, zpow_natCast, mul_pow, mul_pow, inv_pow]; field_simp

/-- one row -/
theorem row_norm (h : nm r F ≠ ⊤) (hr : 0 < r) (hx : ‖x‖ ≤ r) (j : ℕ) : Summable fun k => ‖cf F (j, k) * x.2 ^ k‖ := by
  have a := (nm_summable h hr.le).comp_injective (Prod.mk_right_injective j)
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (a.mul_left (r ^ j)⁻¹)
  have b : ‖x.2‖ ≤ r := (norm_snd_le x).trans hx
  simp only [Function.comp, norm_mul, norm_pow]
  rw [pow_add, show (r ^ j)⁻¹ * (‖cf F (j, k)‖ * (r ^ j * r ^ k)) = ‖cf F (j, k)‖ * r ^ k by field_simp]
  gcongr
theorem ev_iter (h : nm r F ≠ ⊤) (hx : ‖x‖ ≤ r) : ev F x = ∑' j, (∑' k, cf F (j, k) * x.2 ^ k) * x.1 ^ j := by
  rw [ev, (ev_sm h hx).tsum_prod]
  refine tsum_congr fun j => ?_
  rw [← tsum_mul_right]; exact tsum_congr fun k => by ring
theorem row_sm (h : nm r F ≠ ⊤) (hx : ‖x‖ ≤ r) : Summable fun j => ‖(∑' k, cf F (j, k) * x.2 ^ k) * x.1 ^ j‖ := by
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) (ev_norm h hx).prod
  rw [← tsum_mul_right]
  have e : ∀ k, cf F (j, k) * x.2 ^ k * x.1 ^ j = cf F (j, k) * (x.1 ^ j * x.2 ^ k) := fun k => by ring
  simp only [e]
  exact norm_tsum_le_tsum_norm ((ev_norm h hx).prod_factor j)

theorem nm_mul_ne (hF : nm r F ≠ ⊤) (hG : nm r G ≠ ⊤) : nm r (F * G) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hF hG) (nm_mul r _ _)
theorem nm_add_ne (hF : nm r F ≠ ⊤) (hG : nm r G ≠ ⊤) : nm r (F + G) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hF, hG⟩) (nm_add r _ _)
theorem nm_sub_ne (hF : nm r F ≠ ⊤) (hG : nm r G ≠ ⊤) : nm r (F - G) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hF, hG⟩) (nm_sub r _ _)
theorem nm_K_ne (c : ℂ) : nm r (K c) ≠ ⊤ := by rw [nm_K]; exact enorm_ne_top

theorem cau (f g : ℕ → ℂ) (hf : Summable fun n => ‖f n‖) (hg : Summable fun n => ‖g n‖) :
    (∑' n, f n) * (∑' n, g n) = ∑' n, ∑ k ∈ antidiagonal n, f k.1 * g k.2 :=
  tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
theorem cau_sm (f g : ℕ → ℂ) (hf : Summable fun n => ‖f n‖) (hg : Summable fun n => ‖g n‖) :
    Summable fun n => ∑ k ∈ antidiagonal n, f k.1 * g k.2 :=
  (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).of_norm
theorem ev_mul (hr : 0 < r) (hF : nm r F ≠ ⊤) (hG : nm r G ≠ ⊤) (hx : ‖x‖ ≤ r) : ev (F * G) x = ev F x * ev G x := by
  rw [ev_iter (nm_mul_ne hF hG) hx, ev_iter hF hx, ev_iter hG hx,
    cau (fun j => (∑' k, cf F (j, k) * x.2 ^ k) * x.1 ^ j) (fun j => (∑' k, cf G (j, k) * x.2 ^ k) * x.1 ^ j) (row_sm hF hx) (row_sm hG hx)]
  refine tsum_congr fun n => ?_
  have c : ∀ a b : ℕ, (∑' k, cf F (a, k) * x.2 ^ k) * (∑' k, cf G (b, k) * x.2 ^ k) =
      ∑' m, ∑ k ∈ antidiagonal m, cf F (a, k.1) * x.2 ^ k.1 * (cf G (b, k.2) * x.2 ^ k.2) := fun a b =>
    cau (fun k => cf F (a, k) * x.2 ^ k) (fun k => cf G (b, k) * x.2 ^ k) (row_norm hF hr hx a) (row_norm hG hr hx b)
  have s : ∀ a b : ℕ, Summable fun m => ∑ k ∈ antidiagonal m, cf F (a, k.1) * x.2 ^ k.1 * (cf G (b, k.2) * x.2 ^ k.2) := fun a b =>
    cau_sm (fun k => cf F (a, k) * x.2 ^ k) (fun k => cf G (b, k) * x.2 ^ k) (row_norm hF hr hx a) (row_norm hG hr hx b)
  have e : ∑' m, cf (F * G) (n, m) * x.2 ^ m =
      ∑ a ∈ antidiagonal n, (∑' k, cf F (a.1, k) * x.2 ^ k) * (∑' k, cf G (a.2, k) * x.2 ^ k) := by
    rw [sum_congr rfl fun a _ => c a.1 a.2]
    have t := Summable.tsum_finsetSum (s := antidiagonal n) (f := fun (a : ℕ × ℕ) (m : ℕ) =>
      ∑ k ∈ antidiagonal m, cf F (a.1, k.1) * x.2 ^ k.1 * (cf G (a.2, k.2) * x.2 ^ k.2)) fun a _ => s a.1 a.2
    refine Eq.trans (tsum_congr fun m => ?_) t
    rw [cf_mul, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun b hb => ?_
    rw [← mem_antidiagonal.mp hb, pow_add]; ring
  rw [e, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [← mem_antidiagonal.mp ha, pow_add]; ring

theorem nm_pow_ne (hF : nm r F ≠ ⊤) (n : ℕ) : nm r (F ^ n) ≠ ⊤ := by
  induction n with
  | zero => rw [pow_zero, ← K_one]; exact nm_K_ne 1
  | succ n ih => rw [pow_succ]; exact nm_mul_ne ih hF
theorem ev_pow (hr : 0 < r) (hF : nm r F ≠ ⊤) (hx : ‖x‖ ≤ r) (n : ℕ) : ev (F ^ n) x = ev F x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← K_one, ev_K]
  | succ n ih => rw [pow_succ, pow_succ, ev_mul hr (nm_pow_ne hF n) hF hx, ih]

theorem comp_ne {s : ℝ} {c : PowerSeries ℂ} (o : Ord 1 G) (hG : nm r G ≤ ENNReal.ofReal s) (hc : n1 s c ≠ ⊤) : nm r (comp c G) ≠ ⊤ :=
  ne_top_of_le_ne_top hc ((comp_norm o r c).trans (ENNReal.tsum_le_tsum fun i => mul_le_mul' le_rfl ((nm_pow_le r G i).trans (pow_le_pow_left' hG i))))

theorem ev_comp {s : ℝ} {c : PowerSeries ℂ} (hr : 0 < r) (o : Ord 1 G) (hG : nm r G ≤ ENNReal.ofReal s) (hc : n1 s c ≠ ⊤)
    (hx : ‖x‖ ≤ r) : ev (comp c G) x = pe c (ev G x) := by
  have G1 : nm r G ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hG
  set g : ℕ → ℕ × ℕ → ℂ := fun i p => coeff i c * (cf (G ^ i) p * (x.1 ^ p.1 * x.2 ^ p.2)) with hg
  have big : Summable (Function.uncurry g) := by
    refine Summable.of_norm ?_
    refine (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun i => ?_, ?_⟩
    · simp only [Function.uncurry, hg, norm_mul (coeff i c)]
      exact (ev_norm (nm_pow_ne G1 i) hx).mul_left _
    · refine .of_nonneg_of_le (fun i => tsum_nonneg fun _ => norm_nonneg _) (fun i => ?_) (ENNReal.summable_toReal hc)
      simp only [Function.uncurry, hg, norm_mul (coeff i c)]
      rw [tsum_mul_left, ENNReal.toReal_mul, toReal_enorm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have r0 := hr.le
      calc ∑' p : ℕ × ℕ, ‖cf (G ^ i) p * (x.1 ^ p.1 * x.2 ^ p.2)‖ ≤ ∑' p : ℕ × ℕ, ‖cf (G ^ i) p‖ * r ^ (p.1 + p.2) :=
            (ev_norm (nm_pow_ne G1 i) hx).tsum_le_tsum
              (fun p => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (mon_le hx p) (norm_nonneg _)) (nm_summable (nm_pow_ne G1 i) r0)
        _ = (nm r (G ^ i)).toReal := by
            rw [nm, ENNReal.tsum_toReal_eq fun p => ENNReal.mul_ne_top enorm_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
            exact tsum_congr fun p => by rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal r0, toReal_enorm]
        _ ≤ (ENNReal.ofReal s ^ i).toReal := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
            ((nm_pow_le r G i).trans (pow_le_pow_left' hG i))
  have sw := big.tsum_comm
  have L : ev (comp c G) x = ∑' p, ∑' i, g i p := by
    rw [ev]; refine tsum_congr fun p => ?_
    rw [tsum_eq_sum (s := range (p.1 + p.2 + 1)) fun i hi => ?_, cf_comp o, sum_mul]
    · exact sum_congr rfl fun i _ => by rw [hg]; ring
    · simp only [hg]
      rw [(o.pow i) p (by rw [mem_range] at hi; omega)]; ring
  rw [L, sw, pe]
  refine tsum_congr fun i => ?_
  simp only [hg]
  rw [tsum_mul_left, ← ev_pow hr G1 hx i, ev]

/-! ### One variable -/
theorem pe_emb (c : PowerSeries ℂ) (x : ℂ) : pe c x = ev (emb c) (x, 0) := by
  have i : Function.Injective fun i : ℕ => ((i, 0) : ℕ × ℕ) := fun a b h => (Prod.mk.inj h).1
  rw [pe, ev, ← i.tsum_eq (f := fun p : ℕ × ℕ => cf (emb c) p * ((x, (0 : ℂ)).1 ^ p.1 * (x, (0 : ℂ)).2 ^ p.2)) ?_]
  · exact tsum_congr fun i => by rw [cf_emb]; simp
  · rintro ⟨a, b⟩ h
    refine ⟨a, ?_⟩
    by_contra h'
    refine h ?_
    have : b ≠ 0 := fun e => h' (by rw [e])
    simp only [cf_emb, if_neg this, zero_mul]
theorem n1_summable {c : PowerSeries ℂ} (h : n1 r c ≠ ⊤) (hr : 0 ≤ r) : Summable fun i => ‖coeff i c‖ * r ^ i := by
  refine (ENNReal.summable_toReal h).congr fun p => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, toReal_enorm]
theorem n1_of_summable {c : PowerSeries ℂ} (hr : 0 ≤ r) (h : Summable fun i => ‖coeff i c‖ * r ^ i) : n1 r c ≠ ⊤ := by
  have e : ∀ i, ‖coeff i c‖ₑ * ENNReal.ofReal r ^ i = ENNReal.ofReal (‖coeff i c‖ * r ^ i) := fun i => by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_pow hr, ofReal_norm]
  rw [n1, tsum_congr e]; exact h.tsum_ofReal_ne_top
theorem nm_of_summable (hr : 0 ≤ r) (h : Summable fun p : ℕ × ℕ => ‖cf F p‖ * r ^ (p.1 + p.2)) : nm r F ≠ ⊤ := by
  have e : ∀ p : ℕ × ℕ, ‖cf F p‖ₑ * ENNReal.ofReal r ^ (p.1 + p.2) = ENNReal.ofReal (‖cf F p‖ * r ^ (p.1 + p.2)) := fun i => by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_pow hr, ofReal_norm]
  rw [nm, tsum_congr e]; exact h.tsum_ofReal_ne_top
theorem pe_sm {c : PowerSeries ℂ} (h : n1 r c ≠ ⊤) {x : ℂ} (hx : ‖x‖ ≤ r) : Summable fun i => coeff i c * x ^ i :=
  .of_norm (.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => by
    rw [norm_mul, norm_pow]; gcongr) (n1_summable h ((norm_nonneg _).trans hx)))

theorem n1_dd_ne {c : PowerSeries ℂ} {s : ℝ} (hs : 0 < s) (hsr : s < r) (h : n1 r c ≠ ⊤) : n1 s (dd c) ≠ ⊤ := by
  set d := min 1 (Real.log (r / s)) with hd
  have q : 1 < r / s := by rwa [one_lt_div hs]
  have d0 : 0 < d := lt_min one_pos (Real.log_pos q)
  have r0 := hs.trans hsr
  have e : s ≤ r * Real.exp (-d) := by
    have : Real.exp d ≤ r / s := by
      calc Real.exp d ≤ Real.exp (Real.log (r / s)) := Real.exp_le_exp.mpr (min_le_right _ _)
        _ = r / s := Real.exp_log (by positivity)
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    calc s * Real.exp d ≤ s * (r / s) := by gcongr
      _ = r := by field_simp
  refine ne_top_of_le_ne_top ?_ ((n1_mono e _).trans (n1_dd r0 d0 (min_le_left _ _) c))
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h

theorem pe_deriv {c : PowerSeries ℂ} (h : n1 r c ≠ ⊤) {x : ℂ} (hx : ‖x‖ < r) : HasDerivAt (pe c) (pe (dd c) x) x := by
  obtain ⟨s, h1, h2⟩ := exists_between hx
  have s0 : 0 < s := (norm_nonneg _).trans_lt h1
  have S := n1_summable (n1_dd_ne s0 h2 h) s0.le
  have key := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (g := fun i y => coeff i c * y ^ i) (g' := fun i y => coeff i c * (i * y ^ (i - 1)))
    (u := fun i => ‖coeff i c‖ * (i * s ^ (i - 1))) (t := Metric.ball 0 s) (y₀ := 0) (y := x) ?_ Metric.isOpen_ball
    (convex_ball (0 : ℂ) s).isPreconnected (fun i y _ => (hasDerivAt_pow i y).const_mul _) ?_ (Metric.mem_ball_self s0)
    (pe_sm h (by simpa using (s0.trans h2).le)) (by simpa using h1)
  · have e : ∑' i, coeff i c * (i * x ^ (i - 1)) = pe (dd c) x := by
      have : Summable fun i => coeff i c * (i * x ^ (i - 1)) := by
        rw [← summable_nat_add_iff 1]
        refine (pe_sm (n1_dd_ne s0 h2 h) h1.le).congr fun i => ?_
        rw [coeff_dd]; push_cast [Nat.add_sub_cancel]; ring
      rw [this.tsum_eq_zero_add, pe]; simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
      refine tsum_congr fun i => ?_
      rw [coeff_dd]; push_cast [Nat.add_sub_cancel]; ring
    rw [← e]; exact key
  · rw [← summable_nat_add_iff 1]
    refine S.congr fun i => ?_
    rw [coeff_dd, norm_mul, show ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    simp; ring
  · intro i y hy
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have : ‖y‖ ≤ s := by simpa using (Metric.mem_ball.mp hy).le
    gcongr

theorem pe_zero (c : PowerSeries ℂ) : pe c 0 = coeff 0 c := by
  rw [pe, tsum_eq_single 0 fun i hi => by rw [zero_pow hi, mul_zero]]; simp
theorem pe_cos (x : ℂ) : pe cosc x = Complex.cos x := by
  have h1 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (x * Complex.I)
  have h2 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (-x * Complex.I)
  rw [← Complex.exp_eq_exp_ℂ] at h1 h2
  rw [Complex.cos, pe, ← ((h1.add h2).div_const 2).tsum_eq]
  refine tsum_congr fun i => ?_
  rw [coeff_cosc, mul_pow, mul_pow, show (-x) ^ i * Complex.I ^ i = x ^ i * (-Complex.I) ^ i by rw [← mul_pow, ← mul_pow]; ring]
  have : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  field_simp
theorem pe_sin (x : ℂ) : pe sinc x = Complex.sin x := by
  have h1 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (x * Complex.I)
  have h2 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (-x * Complex.I)
  rw [← Complex.exp_eq_exp_ℂ] at h1 h2
  rw [Complex.sin, pe, ← (((h2.sub h1).mul_right Complex.I).div_const 2).tsum_eq]
  refine tsum_congr fun i => ?_
  rw [coeff_sinc, mul_pow, mul_pow, show (-x) ^ i * Complex.I ^ i = x ^ i * (-Complex.I) ^ i by rw [← mul_pow, ← mul_pow]; ring]
  have : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have I0 := Complex.I_ne_zero
  field_simp
  linear_combination (Complex.I ^ i * x ^ i - (-Complex.I) ^ i * x ^ i) * Complex.I_sq
theorem n1_trig {c : PowerSeries ℂ} (h : ∀ i, ‖coeff i c‖ ≤ 1 / i.factorial) (hr : 0 ≤ r) : n1 r c ≠ ⊤ :=
  n1_of_summable hr (.of_nonneg_of_le (fun _ => by positivity) (fun i => by
    calc ‖coeff i c‖ * r ^ i ≤ 1 / i.factorial * r ^ i := by gcongr; exact h i
      _ = r ^ i / i.factorial := by ring) (Real.summable_pow_div_factorial r))
theorem n1_cos (hr : 0 ≤ r) : n1 r cosc ≠ ⊤ := n1_trig (fun i => by
  rw [coeff_cosc, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
  have : ‖Complex.I ^ i + (-Complex.I) ^ i‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
  calc _ ≤ 2 / (2 * (i.factorial : ℝ)) := by gcongr
    _ = _ := by field_simp) hr
theorem n1_sin (hr : 0 ≤ r) : n1 r sinc ≠ ⊤ := n1_trig (fun i => by
  rw [coeff_sinc, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_natCast, Complex.norm_ofNat]
  have : ‖Complex.I ^ i - (-Complex.I) ^ i‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
  calc _ ≤ 2 / (2 * 1 * (i.factorial : ℝ)) := by gcongr
    _ = _ := by field_simp) hr

/-! ### Analyticity -/
/-- the monomial z^j w^{n-j} as a multilinear map -/
noncomputable def mono (n j : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin n => ℂ × ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ).compContinuousLinearMap
    fun i => if (i : ℕ) < j then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ
theorem mono_norm (n j : ℕ) : ‖mono n j‖ ≤ 1 := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin, one_mul]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  split_ifs
  · exact ContinuousLinearMap.norm_fst_le ..
  · exact ContinuousLinearMap.norm_snd_le ..
theorem mono_apply (a b : ℕ) (x : ℂ × ℂ) : mono (a + b) a (fun _ => x) = x.1 ^ a * x.2 ^ b := by
  rw [mono, ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn,
    Fin.prod_univ_add]
  congr 1
  · simp
  · simp
noncomputable def fps (F : DS) : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ := fun n => ∑ p ∈ antidiagonal n, cf F p • mono n p.1
theorem fps_apply (F : DS) (n : ℕ) (x : ℂ × ℂ) : fps F n (fun _ => x) = ∑ p ∈ antidiagonal n, cf F p * (x.1 ^ p.1 * x.2 ^ p.2) := by
  rw [fps, ContinuousMultilinearMap.sum_apply]
  refine sum_congr rfl fun p hp => ?_
  obtain rfl := mem_antidiagonal.mp hp
  rw [ContinuousMultilinearMap.smul_apply, mono_apply, smul_eq_mul]

theorem ev_fps (hr : 0 < r) (h : nm r F ≠ ⊤) : HasFPowerSeriesOnBall (ev F) (fps F) 0 (ENNReal.ofReal r) := by
  have S := nm_summable h hr.le
  refine ⟨?_, ENNReal.ofReal_pos.mpr hr, fun {y} hy => ?_⟩
  · rw [ENNReal.ofReal]
    refine FormalMultilinearSeries.le_radius_of_bound _ (∑' p : ℕ × ℕ, ‖cf F p‖ * r ^ (p.1 + p.2)) fun n => ?_
    rw [Real.coe_toNNReal r hr.le]
    calc ‖fps F n‖ * r ^ n ≤ (∑ p ∈ antidiagonal n, ‖cf F p‖) * r ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
          rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (mono_norm _ _)
      _ = ∑ p ∈ antidiagonal n, ‖cf F p‖ * r ^ (p.1 + p.2) := by
          rw [sum_mul]; exact sum_congr rfl fun p hp => by rw [mem_antidiagonal.mp hp]
      _ ≤ _ := S.sum_le_tsum _ fun _ _ => by positivity
  · have hy' : ‖y‖ ≤ r := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hy
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hy |>.le
    rw [zero_add]
    simp only [fps_apply]
    have H := (ev_sm h hy').hasSum
    have H' := (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr H
    have H2 := H'.sigma fun n => hasSum_fintype _
    refine Eq.mp (congrArg (fun f => HasSum f _) (funext fun n => ?_)) H2
    rw [← sum_coe_sort (antidiagonal n)]; rfl
theorem ev_an (hr : 0 < r) (h : nm r F ≠ ⊤) (hx : ‖x‖ < r) : AnalyticAt ℂ (ev F) x :=
  (ev_fps hr h).analyticAt_of_mem (by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]; exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hx)
theorem pe_an {c : PowerSeries ℂ} (hr : 0 < r) (h : n1 r c ≠ ⊤) {x : ℂ} (hx : ‖x‖ < r) : AnalyticAt ℂ (pe c) x := by
  have e : pe c = ev (emb c) ∘ fun x => (x, 0) := funext fun x => pe_emb c x
  rw [e]
  refine AnalyticAt.comp (g := ev (emb c)) (f := fun x : ℂ => (x, (0 : ℂ))) ?_ (analyticAt_id.prod analyticAt_const)
  exact ev_an hr (by rwa [← n1_emb]) (by rw [Prod.norm_def, norm_zero]; exact max_lt hx hr)

/-- the linear part -/
theorem ev_lin (hr : 0 < r) (h : nm r F ≠ ⊤) :
    HasStrictFDerivAt (ev F) (cf F (1, 0) • ContinuousLinearMap.fst ℂ ℂ ℂ + cf F (0, 1) • ContinuousLinearMap.snd ℂ ℂ ℂ) 0 := by
  have := (ev_fps hr h).hasFPowerSeriesAt.hasStrictFDerivAt
  convert this using 1
  refine ContinuousLinearMap.ext fun x => ?_
  have e := fps_apply F 1 x
  rw [show antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} from rfl, sum_pair (by decide)] at e
  rw [continuousMultilinearCurryFin1_apply]
  refine Eq.trans ?_ (e.symm.trans (congrArg _ (funext fun i => by simp [Subsingleton.elim i 0])))
  simp; ring

/-- a series vanishing near 0 on the real line is zero -/
theorem pe_inj {c : PowerSeries ℂ} (hr : 0 < r) (h : n1 r c ≠ ⊤) (z : ∀ᶠ x : ℝ in 𝓝 0, pe c x = 0) : c = 0 := by
  have key : ∀ n : ℕ, ∀ (c : PowerSeries ℂ) (r : ℝ), 0 < r → n1 r c ≠ ⊤ → (∀ᶠ x : ℝ in 𝓝 0, pe c x = 0) → coeff n c = 0 := by
    intro n
    induction n with
    | zero =>
      intro c r _ _ z
      have := z.self_of_nhds
      rwa [Complex.ofReal_zero, pe_zero] at this
    | succ n ih =>
      intro c r hr h z
      have d := ih (dd c) (r / 2) (by positivity) (n1_dd_ne (by positivity) (by linarith) h) ?_
      · rw [coeff_dd] at d
        exact (mul_eq_zero.mp d).resolve_right (by exact_mod_cast n.succ_ne_zero)
      · have hb : ∀ᶠ x : ℝ in 𝓝 0, |x| < r := by
          have := Metric.ball_mem_nhds (0 : ℝ) hr
          filter_upwards [this] with x hx using by simpa using hx
        filter_upwards [z.eventually_nhds, hb] with x hx hxr
        have h1 := (pe_deriv h (x := x) (by simpa using hxr)).comp_ofReal
        have h2 : HasDerivAt (fun y : ℝ => pe c y) 0 x := (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hx
        exact h1.unique h2
  exact PowerSeries.ext fun n => by rw [key n c r hr h z, map_zero]
end Treschev
