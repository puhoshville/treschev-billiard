import Treschev.Angle
import Treschev.StepQ
set_option linter.deprecated false

/-! The condition S(r,β) and its consequences. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

private theorem emb_ord' {n : ℕ} {g : PowerSeries ℂ} (h : ∀ i < n, coeff i g = 0) : Ord n (emb g) := fun p hp => by
  rw [cf_emb]; split_ifs
  · exact h _ (by omega)
  · rfl
/-- wn of a composition. -/
private theorem comp_wn (r : ℝ) {G : DS} (hG : Ord 1 G) (c) : wn r (comp c G) ≤ ∑' i, ‖coeff i c‖ₑ * wn r (G ^ i) := by
  unfold wn
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [cf_comp hG]
  refine (mul_le_mul' (mul_le_mul' (enorm_sum_le _ _) le_rfl) le_rfl).trans ?_
  rw [sum_mul, sum_mul]
  refine le_trans (sum_le_sum fun i _ => ?_) (ENNReal.sum_le_tsum (range (p.1 + p.2 + 1)))
  rw [enorm_mul, mul_assoc, mul_assoc, mul_assoc]
private theorem wn_one (r : ℝ) : wn r 1 = 1 := by
  unfold wn; rw [tsum_eq_single (0, 0) (fun p h => by rw [cf_one, if_neg h]; simp)]; simp [cf_one]
/-- cos d - 1 = O(‖d‖). -/
private theorem cos_wn {r y : ℝ} {G : DS} (hG : Ord 1 G) (hy : 0 ≤ y) (hy1 : y ≤ 1) (h : wn r G ≤ ENNReal.ofReal y) :
    wn r (comp cosc G - 1) ≤ ENNReal.ofReal (2 * y) := by
  have gp : ∀ i, wn r (G ^ i) ≤ ENNReal.ofReal (y ^ i) := fun i => by
    induction i with
    | zero => rw [pow_zero, wn_one]; simp
    | succ i ih => rw [pow_succ, pow_succ, ENNReal.ofReal_mul (by positivity)]; exact (wn_mul r _ _).trans (mul_le_mul' ih h)
  have e : comp cosc G - 1 = comp (cosc - 1) G := by
    rw [sub_eq_add_neg, sub_eq_add_neg, comp_add hG, comp_negl hG, comp_one hG]
  have s : Summable fun i : ℕ => (1 : ℝ) / i.factorial := by simpa using Real.summable_pow_div_factorial 1
  have s' : Summable fun i : ℕ => (1 : ℝ) / (i + 1).factorial := (summable_nat_add_iff 1).mpr s
  have v : ∑' i : ℕ, (1 : ℝ) / (i + 1).factorial = Real.exp 1 - 1 := by
    have a := s.tsum_eq_zero_add
    have b : ∑' i : ℕ, (1 : ℝ) / i.factorial = Real.exp 1 := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; simp
    rw [b] at a; rw [a]; simp
  rw [e]
  refine (comp_wn r hG _).trans ?_
  rw [tsum_eq_zero_add' ENNReal.summable]
  have c0 : coeff 0 (cosc - 1) = 0 := by rw [map_sub, coeff_cosc]; simp
  rw [c0, enorm_zero, zero_mul, zero_add]
  calc _ ≤ ∑' i : ℕ, ENNReal.ofReal (1 / (i + 1).factorial * y) := ENNReal.tsum_le_tsum fun i => by
        rw [ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ((gp _).trans (ENNReal.ofReal_le_ofReal ?_))
        · rw [map_sub, PowerSeries.coeff_one, if_neg (by omega), sub_zero]; exact cos_coef _
        · rw [pow_succ]; exact mul_le_of_le_one_left hy (pow_le_one₀ hy hy1)
    _ = ENNReal.ofReal ((Real.exp 1 - 1) * y) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (s'.mul_right y), tsum_mul_right, v]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [Real.exp_one_lt_d9])

private theorem wn_rot {r : ℝ} {lam : ℂ} (h : ‖lam‖ = 1) (F : DS) : wn r (rot lam F) ≤ wn r F :=
  wn_le r fun p => by rw [cf_rot, norm_mul, norm_zpow, h, one_zpow, one_mul]
private theorem wn_neg (r : ℝ) (F : DS) : wn r (-F) ≤ wn r F := wn_le r fun p => by rw [cf_neg, norm_neg]
private theorem wn_mm {r x : ℝ} {κ μ : ℂ} (hμ : ‖μ‖ = 1) (hx : 0 ≤ x) {F : DS} (h : wn r F ≤ ENNReal.ofReal x) :
    wn r (mm κ μ F) ≤ ENNReal.ofReal (‖κ‖ * x) := by
  have hi : ‖μ⁻¹‖ = 1 := by rw [norm_inv, hμ, inv_one]
  rw [mm, kk, wn_K_mul, ← ofReal_norm, show ‖κ‖ * x = ‖κ / 2‖ * (x + x) by simp; ring, ENNReal.ofReal_mul (norm_nonneg _),
    ENNReal.ofReal_add hx hx]
  exact mul_le_mul' le_rfl ((wn_add r _ _).trans (add_le_add ((wn_rot hi F).trans h) ((wn_rot hμ F).trans h)))
private theorem wn_dm {r x : ℝ} {μ : ℂ} (hμ : ‖μ‖ = 1) (hx : 0 ≤ x) {F : DS} (h : wn r F ≤ ENNReal.ofReal x) :
    wn r (dm μ F) ≤ ENNReal.ofReal x := by
  have hi : ‖μ⁻¹‖ = 1 := by rw [norm_inv, hμ, inv_one]
  rw [dm, ll, wn_K_mul, ← ofReal_norm, sub_eq_add_neg]
  refine (mul_le_mul' le_rfl ((wn_add r _ _).trans (add_le_add ((wn_rot hi F).trans h)
    ((wn_neg r _).trans ((wn_rot hμ F).trans h))))).trans ?_
  rw [← ENNReal.ofReal_add hx hx, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by simp; ring))
private theorem wn_chi0 {r : ℝ} : wn r chi0 ≤ ENNReal.ofReal (64 * r) := by
  have a : wn r zz ≤ ENNReal.ofReal r * 32 := by
    unfold wn; rw [tsum_eq_single (1, 0) (fun p h => by rw [← pow_one zz, cf_Xpow, if_neg h]; simp), ← pow_one zz, cf_Xpow]
    simp; rw [mul_comm]; norm_num
  have b : wn r ww ≤ ENNReal.ofReal r * 32 := by
    unfold wn; rw [tsum_eq_single (0, 1) (fun p h => by rw [← pow_one ww, cf_wpow, if_neg h]; simp), ← pow_one ww, cf_wpow]
    simp; rw [mul_comm]; norm_num
  refine (wn_add r _ _).trans ((add_le_add a b).trans (le_of_eq ?_))
  rw [← mul_add, mul_comm 64 r, ENNReal.ofReal_mul' (by norm_num)]; norm_num

/-- e(x,x) = 1, since d is antisymmetric. -/
private theorem ediag_CC {μ : ℂ} {φ : DS} (o : Ord 1 φ) (s : sw φ = φ) : Phi 1 1 (CC μ φ) = 1 := by
  have d0 : Phi 1 1 (dm μ φ) = 0 := by
    ext N
    have h : ∀ p, cf (dm μ φ) p.swap = -cf (dm μ φ) p := fun p => by rw [← cf_sw, sw_dm s, cf_neg]
    have := Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (s := antidiagonal N) (t := antidiagonal N)
      (f := fun p => cf (dm μ φ) p.swap) (g := cf (dm μ φ)) (fun p => by simp [add_comm]) (fun p _ => rfl)
    rw [sum_congr rfl fun p _ => h p, sum_neg_distrib] at this
    rw [coeff_diag, map_zero]; exact self_eq_neg.mp this.symm
  ext N
  rw [coeff_diag, sum_congr rfl fun p hp => by
    rw [CC, cf_comp (dm_ord o), HasAntidiagonal.mem_antidiagonal.mp hp], sum_comm]
  simp_rw [← mul_sum, ← coeff_diag, Phi_pow, d0]
  rw [sum_range_succ']
  simp [coeff_cosc]

/-- **Definition 4.1.** The condition S(r,β): the pair (q,χ) is β-close to (q°,χ°) on radius r, and m(x,x) = x. -/
structure St (θ : ℝ) (q : PowerSeries ℂ) (φ : DS) (r β : ℝ) : Prop where
  rpos : 0 < r
  rle : r ≤ β
  even : EvenQ q
  qord : ∀ i < 4, coeff i (q - q0 θ) = 0
  odd : OddS φ
  sym : Sym φ
  ford : Ord 3 (φ - chi0)
  norm : Phi 1 1 (mm (ka θ) (mu θ) φ) = X
  qn : wn r (emb (q - q0 θ)) ≤ ENNReal.ofReal (r ^ 2 * β)
  fn : wn r (φ - chi0) ≤ ENNReal.ofReal (r * β)

variable {θ r β : ℝ} {q : PowerSeries ℂ} {φ : DS}

theorem St.bpos (s : St θ q φ r β) : 0 < β := s.rpos.trans_le s.rle
theorem St.mono (s : St θ q φ r β) {r' β' : ℝ} (h0 : 0 < r') (hr : r' ≤ r) (hβ : β ≤ β') : St θ q φ r' β' := by
  have b0 := s.bpos
  have r0 := s.rpos
  have x1 : r' / r ≤ 1 := div_le_one_of_le₀ hr r0.le
  refine ⟨h0, hr.trans (s.rle.trans hβ), s.even, s.qord, s.odd, s.sym, s.ford, s.norm, ?_, ?_⟩
  · refine (wn_low (k := 2) (emb_ord' fun i hi => s.qord i (by omega)) h0.le hr r0).trans ((mul_le_mul' le_rfl s.qn).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = r' ^ 2 * β := by rw [div_pow]; field_simp
      _ ≤ _ := by gcongr
  · refine (wn_low (k := 1) (s.ford.mono (by omega)) h0.le hr r0).trans ((mul_le_mul' le_rfl s.fn).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = r' * β := by rw [pow_one]; field_simp
      _ ≤ _ := by gcongr
theorem St.ord (s : St θ q φ r β) : Ord 1 φ := fun p hp => s.odd p (by rw [show p.1 + p.2 = 0 by omega]; simp)
theorem St.sw_eq (s : St θ q φ r β) : sw φ = φ := ext_cf fun p => by rw [cf_sw, s.sym]

/-- What closeness gives (Lemma 4.3), with one constant C. -/
structure Conseq (θ : ℝ) (q : PowerSeries ℂ) (φ : DS) (r β C : ℝ) : Prop where
  ad : Adapted (mm (ka θ) (mu θ) φ) (CC (mu θ) φ) r (1 / 8)
  d1 : nm r (dm (mu θ) φ) ≤ ENNReal.ofReal 1
  fz : nm r (dz φ - 1) ≤ ENNReal.ofReal β
  fw : nm r (dw φ - 1) ≤ ENNReal.ofReal β
  q0' : nm r (QQ (ka θ) (mu θ) φ q) ≤ ENNReal.ofReal C
  q1 : nm r (QQ (ka θ) (mu θ) φ (dd q)) ≤ ENNReal.ofReal C
  q2 : nm r (QQ (ka θ) (mu θ) φ (dd (dd q))) ≤ ENNReal.ofReal C
  rem0 : ∀ {ϱ y : ℝ} {η : DS}, 0 < ϱ → 0 ≤ y → ϱ + y ≤ r → Ord 1 η → nm ϱ η ≤ ENNReal.ofReal y →
    nm ϱ (comp q (mm (ka θ) (mu θ) φ + η) - comp q (mm (ka θ) (mu θ) φ) - comp (dd q) (mm (ka θ) (mu θ) φ) * η) ≤
      ENNReal.ofReal (C * y ^ 2)
  rem1 : ∀ {ϱ y : ℝ} {η : DS}, 0 < ϱ → 0 ≤ y → ϱ + y ≤ r → Ord 1 η → nm ϱ η ≤ ENNReal.ofReal y →
    nm ϱ (comp (dd q) (mm (ka θ) (mu θ) φ + η) - comp (dd q) (mm (ka θ) (mu θ) φ) -
      comp (dd (dd q)) (mm (ka θ) (mu θ) φ) * η) ≤ ENNReal.ofReal (C * r⁻¹ * y ^ 2)
  om : nm r (Wr (mu θ * mu θ) (hh (ka θ) (mu θ) q φ) (dz φ) (dw φ) - K (om0 θ)) ≤ ENNReal.ofReal (‖om0 θ‖ / 2)

/-- Sums over the coefficients of q - q° and q. -/
theorem St.psum (s : St θ q φ r β) (a : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i : ℕ, 4 ≤ i → a i ≤ M * (((i : ℝ) + 1) ^ 5 * r ^ i)) :
    ∑' i, ‖coeff i (q - q0 θ)‖ₑ * ENNReal.ofReal (a i) ≤ ENNReal.ofReal (M * (r ^ 2 * β)) := by
  have r0 := s.rpos
  rw [ENNReal.ofReal_mul hM]
  refine le_trans ?_ (mul_le_mul' le_rfl s.qn)
  rw [wn_emb, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rcases Nat.lt_or_ge i 4 with hi | hi
  · rw [s.qord i hi]; simp
  · rw [mul_assoc, mul_left_comm]
    refine mul_le_mul' le_rfl ((ENNReal.ofReal_le_ofReal (h i hi)).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow r0.le,
      show (i : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
theorem St.qsum (s : St θ q φ r β) (a : ℕ → ℝ) {M : ℝ} (h0 : ∀ i, 0 ≤ a i) (hM : 0 ≤ M)
    (h : ∀ i : ℕ, 4 ≤ i → a i ≤ M * (((i : ℝ) + 1) ^ 5 * r ^ i)) :
    ∑' i, ‖coeff i q‖ₑ * ENNReal.ofReal (a i) ≤ ENNReal.ofReal (a 0 + 2 * a 2 + M * (r ^ 2 * β)) := by
  have b0 := s.bpos
  have a0 := h0 0
  have a2 := h0 2
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  have e : ∑' i, ‖coeff i (q0 θ)‖ₑ * ENNReal.ofReal (a i) ≤ ENNReal.ofReal (a 0 + 2 * a 2) := by
    rw [tsum_eq_sum (s := range 3) (fun i hi => by
      rw [mem_range, not_lt] at hi
      rw [coeff_q0, if_neg (by omega), if_neg (by omega)]; simp)]
    simp only [sum_range_succ, sum_range_zero, coeff_q0]
    rw [ENNReal.ofReal_add a0 (by positivity), ENNReal.ofReal_mul (by norm_num)]
    simp only [if_true, one_ne_zero, two_ne_zero, if_false, OfNat.one_ne_ofNat, enorm_one, enorm_zero, zero_mul, one_mul, zero_add, add_zero]
    refine add_le_add le_rfl (mul_le_mul' ?_ le_rfl)
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.sin_sq_add_cos_sq (θ / 2), sq_nonneg (Real.cos (θ / 2))])
  refine le_trans ?_ (add_le_add e (s.psum a hM h))
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← add_mul]
  refine mul_le_mul' (le_trans (le_of_eq ?_) (enorm_add_le _ _)) le_rfl
  rw [← map_add, add_sub_cancel]
private theorem dd_sum (g : PowerSeries ℂ) (b : ℕ → ℝ) :
    ∑' i, ‖coeff i (dd g)‖ₑ * ENNReal.ofReal (b i) = ∑' i, ‖coeff i g‖ₑ * ENNReal.ofReal (i * b (i - 1)) := by
  rw [tsum_eq_zero_add' (f := fun i : ℕ => ‖coeff i g‖ₑ * ENNReal.ofReal (i * b (i - 1))) ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero, mul_zero, zero_add, Nat.add_sub_cancel]
  refine tsum_congr fun i => ?_
  rw [coeff_dd, enorm_mul, ENNReal.ofReal_mul (by positivity), mul_assoc, ← ofReal_norm ((i : ℂ) + 1)]
  congr 3
  rw [show ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
private theorem pw {x P r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (n k : ℕ) (hk : k ≤ 4) (h : P ≤ ((n : ℝ) + 5) ^ 5) :
    x * P * r ^ (n + 4 - k) ≤ x / r ^ k * ((((n + 4 : ℕ) : ℝ) + 1) ^ 5 * r ^ (n + 4)) := by
  have e : r ^ (n + 4) = r ^ (n + 4 - k) * r ^ k := by rw [← pow_add]; congr 1; omega
  rw [e, show (((n + 4 : ℕ) : ℝ) + 1) = n + 5 by push_cast; ring]
  calc _ ≤ x * ((n : ℝ) + 5) ^ 5 * r ^ (n + 4 - k) := by gcongr
    _ = _ := by field_simp

/-- The five sums of Lemma 4.3 (c). -/
theorem St.c0 (s : St θ q φ r β) (h1 : β ≤ 1) : ∑' i, ‖coeff i q‖ₑ * ENNReal.ofReal (2 * ((i : ℝ) + 1) * r ^ i) ≤ ENNReal.ofReal 18 := by
  have r0 := s.rpos
  have b0 := s.bpos
  have r2 : r ^ 2 ≤ 1 := pow_le_one₀ r0.le (s.rle.trans h1)
  refine (s.qsum _ (M := 2) (fun i => by positivity) (by norm_num) fun i hi => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have := pw (x := 2) (P := ((n + 4 : ℕ) : ℝ) + 1) (by norm_num) r0 n 0 (by norm_num) (by
      push_cast; rw [← sub_nonneg]; ring_nf; positivity)
    simpa using this
  · norm_num; nlinarith [mul_le_mul r2 h1 b0.le zero_le_one]
theorem St.c1 (s : St θ q φ r β) (h1 : β ≤ 1) :
    ∑' i, ‖coeff i (dd q)‖ₑ * ENNReal.ofReal (2 * ((i : ℝ) + 1) * r ^ i) ≤ ENNReal.ofReal 18 := by
  have r0 := s.rpos
  have b0 := s.bpos
  have r1 := s.rle.trans h1
  rw [dd_sum]
  refine (s.qsum _ (M := 2 / r ^ 1) (fun i => by positivity) (by positivity) fun i hi => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    refine le_trans (le_of_eq ?_) (pw (x := 2) (P := ((n : ℝ) + 4) * (n + 4)) (by norm_num) r0 n 1 (by norm_num) (by
      rw [← sub_nonneg]; ring_nf; positivity))
    rw [show n + 4 - 1 = n + 3 by omega]; push_cast; ring
  · have : 2 / r ^ 1 * (r ^ 2 * β) = 2 * (r * β) := by field_simp
    rw [this]; norm_num; nlinarith [mul_le_mul r1 h1 b0.le zero_le_one]
private theorem c2_le (r0 : 0 < r) (i : ℕ) (hi : 4 ≤ i) : (i : ℝ) * (((i - 1 : ℕ) : ℝ) * (2 * (((i - 1 - 1 : ℕ) : ℝ) + 1) * r ^ (i - 1 - 1))) ≤
    2 / r ^ 2 * (((i : ℝ) + 1) ^ 5 * r ^ i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  refine le_trans (le_of_eq ?_) (pw (x := 2) (P := ((n : ℝ) + 4) * ((n + 3) * (n + 3))) (by norm_num) r0 n 2 (by norm_num) (by
    rw [← sub_nonneg]; ring_nf; positivity))
  rw [show n + 4 - 1 = n + 3 by omega, show n + 3 - 1 = n + 2 by omega, show n + 4 - 2 = n + 2 by omega]; push_cast; ring
theorem St.c2 (s : St θ q φ r β) (h1 : β ≤ 1) :
    ∑' i, ‖coeff i (dd (dd q))‖ₑ * ENNReal.ofReal (2 * ((i : ℝ) + 1) * r ^ i) ≤ ENNReal.ofReal 18 := by
  have r0 := s.rpos
  have b0 := s.bpos
  rw [dd_sum, dd_sum]
  refine (s.qsum _ (M := 2 / r ^ 2) (fun i => by positivity) (by positivity) (c2_le r0)).trans (ENNReal.ofReal_le_ofReal ?_)
  have : 2 / r ^ 2 * (r ^ 2 * β) = 2 * β := by field_simp
  rw [this]; norm_num; linarith
theorem St.c3 (s : St θ q φ r β) (h1 : β ≤ 1) {y : ℝ} :
    ∑' i : ℕ, ‖coeff i q‖ₑ * ENNReal.ofReal (2 * y ^ 2 * ((i : ℝ) + 1) * (i.choose 2 : ℝ) * r ^ (i - 2)) ≤ ENNReal.ofReal (18 * y ^ 2) := by
  have r0 := s.rpos
  have b0 := s.bpos
  refine (s.qsum _ (M := 2 * y ^ 2 / r ^ 2) (fun i => by positivity) (by positivity) fun i hi => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    refine le_trans (le_of_eq ?_) (pw (x := 2 * y ^ 2) (P := (((n + 4 : ℕ) : ℝ) + 1) * ((n + 4).choose 2 : ℝ)) (by positivity) r0 n 2 (by norm_num) ?_)
    · ring
    · have c : ((n + 4).choose 2 : ℝ) ≤ ((n + 4 : ℕ) : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow (n + 4) 2
      calc _ ≤ (((n + 4 : ℕ) : ℝ) + 1) * ((n + 4 : ℕ) : ℝ) ^ 2 := by gcongr
        _ ≤ _ := by push_cast; rw [← sub_nonneg]; ring_nf; positivity
  · have : 2 * y ^ 2 / r ^ 2 * (r ^ 2 * β) = 2 * y ^ 2 * β := by field_simp
    rw [this]; norm_num; nlinarith [sq_nonneg y]
theorem St.c4 (s : St θ q φ r β) (h1 : β ≤ 1) {y : ℝ} :
    ∑' i : ℕ, ‖coeff i (dd q)‖ₑ * ENNReal.ofReal (2 * y ^ 2 * ((i : ℝ) + 1) * (i.choose 2 : ℝ) * r ^ (i - 2)) ≤
      ENNReal.ofReal (18 * r⁻¹ * y ^ 2) := by
  have r0 := s.rpos
  have b0 := s.bpos
  rw [dd_sum]
  refine (s.qsum _ (M := 2 * y ^ 2 / r ^ 3) (fun i => by positivity) (by positivity) fun i hi => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    refine le_trans (le_of_eq ?_) (pw (x := 2 * y ^ 2) (P := ((n : ℝ) + 4) * ((n + 4) * ((n + 3).choose 2 : ℝ))) (by positivity) r0 n 3 (by norm_num) ?_)
    · rw [show n + 4 - 1 = n + 3 by omega, show n + 3 - 2 = n + 1 by omega, show n + 4 - 3 = n + 1 by omega]; push_cast; ring
    · have c : ((n + 3).choose 2 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow (n + 3) 2
      calc _ ≤ ((n : ℝ) + 4) * ((n + 4) * ((n + 3 : ℕ) : ℝ) ^ 2) := by gcongr
        _ ≤ _ := by push_cast; rw [← sub_nonneg]; ring_nf; positivity
  · have e : 2 * y ^ 2 / r ^ 3 * (r ^ 2 * β) = 2 * (r⁻¹ * y ^ 2) * β := by field_simp
    have p : 0 ≤ r⁻¹ * y ^ 2 := by positivity
    rw [e]; norm_num; nlinarith

theorem St.d_wn (s : St θ q φ r β) (h1 : β ≤ 1) : wn r (dm (mu θ) φ) ≤ ENNReal.ofReal (65 * β) := by
  have r0 := s.rpos
  have b0 := s.bpos
  refine wn_dm mu_norm (by positivity) ?_
  rw [show φ = chi0 + (φ - chi0) by ring]
  refine (wn_add r _ _).trans ((add_le_add wn_chi0 s.fn).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith [s.rle, mul_le_of_le_one_right r0.le h1])
theorem St.C_wn (s : St θ q φ r β) (hb : β ≤ 1 / 1040) : wn r (CC (mu θ) φ - 1) ≤ ENNReal.ofReal (130 * β) := by
  have b0 := s.bpos
  exact (cos_wn (dm_ord s.ord) (by positivity) (by linarith) (s.d_wn (by linarith))).trans (ENNReal.ofReal_le_ofReal (by linarith))
/-- Lemma 4.3 (a). -/
theorem St.adapt (s : St θ q φ r β) (hθ : Real.cos (θ / 2) ≠ 0) (hb : β ≤ 1 / 1040) (hk : ‖ka θ‖ * β ≤ 1 / 8) :
    Adapted (mm (ka θ) (mu θ) φ) (CC (mu θ) φ) r (1 / 8) := by
  have r0 := s.rpos
  have b0 := s.bpos
  have p := par_of_odd s.odd
  refine ⟨r0, by norm_num, le_rfl, fun x => ?_, even_of_par (par_mm p), s.norm, fun x => ?_, fun x hx => ?_, ediag_CC s.ord s.sw_eq, ?_, ?_⟩
  · rw [← cf_sw, sw_mm s.sw_eq]
  · rw [← cf_sw, sw_C s.ord s.sw_eq]
  · have c : par (CC (mu θ) φ) = CC (mu θ) φ := by rw [CC, hom_comp hom_par (dm_ord s.ord), par_dm p, comp_cos_neg (dm_ord s.ord)]
    have := congrArg (fun F => cf F x) c
    simp only [par, cf_mult, hx.neg_one_pow] at this
    exact self_eq_neg.mp (by linear_combination -this)
  · have e : mm (ka θ) (mu θ) φ - lin = mm (ka θ) (mu θ) (φ - chi0) := by
      have := mm_add (κ := ka θ) (μ := mu θ) (φ := chi0) (u := φ - chi0)
      rw [add_sub_cancel] at this
      rw [this, mm_chi0 hθ, lin]; ring
    rw [e]
    refine (wn_mm mu_norm (by positivity) s.fn).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith
  · exact (s.C_wn hb).trans (ENNReal.ofReal_le_ofReal (by linarith))
/-- Lemma 4.3 (b). -/
theorem St.z_near (s : St θ q φ r β) : nm r (dz φ - 1) ≤ ENNReal.ofReal β := by
  have r0 := s.rpos
  have e : dz φ - 1 = dz (φ - chi0) := by
    rw [der_dz.sub]; congr 1
    refine ext_cf fun p => ?_
    rw [dz, cf_ofCf, chi0, cf_add, ← pow_one zz, ← pow_one ww, cf_Xpow, cf_wpow, cf_one]
    rcases p with ⟨a, b⟩; simp
    rcases a with _ | a <;> simp
  rw [e]
  refine (dz_wn r0 _).trans ((mul_le_mul' le_rfl s.fn).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))
theorem St.w_near (s : St θ q φ r β) : nm r (dw φ - 1) ≤ ENNReal.ofReal β := by
  have e : dw φ - 1 = sw (dz φ - 1) := by rw [hom_sw.sub, hom_sw.one, dz_sw, sw_sw, s.sw_eq]
  rw [e, nm_sw]; exact s.z_near
/-- Remainders of first order. -/
private theorem taylor_two {m e η : DS} {ϱ y x : ℝ} (h : Adapted m e r (1 / 8)) (hϱ : 0 < ϱ) (hy : 0 ≤ y) (hr : ϱ + y ≤ r) (oη : Ord 1 η)
    (nη : nm ϱ η ≤ ENNReal.ofReal y) (g : PowerSeries ℂ)
    (hg : ∑' i : ℕ, ‖coeff i g‖ₑ * ENNReal.ofReal (2 * y ^ 2 * ((i : ℝ) + 1) * (i.choose 2 : ℝ) * r ^ (i - 2)) ≤ ENNReal.ofReal x) :
    nm ϱ (comp g (m + η) - comp g m - comp (dd g) m * η) ≤ ENNReal.ofReal x := by
  have b := taylor_nm h hϱ hy hr oη nη g 2
  have t0 : tay g m η 0 = comp g m := by simp [tay, K_one]
  have t1 : tay g m η 1 = comp (dd g) m * η := by simp [tay, K_one]
  rw [sum_range_succ, sum_range_one, t0, t1, ← sub_sub] at b
  exact b.trans hg

/-- Lemma 4.3 (d): q(m), q''(m) are close to constants. -/
theorem St.q_near (s : St θ q φ r β) (h1 : β ≤ 1) (h : Adapted (mm (ka θ) (mu θ) φ) (CC (mu θ) φ) r (1 / 8)) :
    nm r (QQ (ka θ) (mu θ) φ q - 1) ≤ ENNReal.ofReal (14 * β) := by
  have r0 := s.rpos
  have b0 := s.bpos
  have o := mm_ord (κ := ka θ) (μ := mu θ) s.ord
  set t : ℂ := ((2 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) with ht
  have e : QQ (ka θ) (mu θ) φ q - 1 = comp (q - q0 θ) (mm (ka θ) (mu θ) φ) + K t * mm (ka θ) (mu θ) φ ^ 2 := by
    have : q = (q - q0 θ) + (1 + PowerSeries.C t * X ^ 2) := by rw [q0]; ring
    conv_lhs => rw [QQ, this, comp_add o, comp_add o, comp_one o, comp_smul o, comp_pow o, comp_X o]
    ring
  have a : nm r (comp (q - q0 θ) (mm (ka θ) (mu θ) φ)) ≤ ENNReal.ofReal (2 * (r ^ 2 * β)) :=
    (comp_nm h _).trans (s.psum _ (by norm_num) fun i hi => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
      have := pw (x := 2) (P := ((n + 4 : ℕ) : ℝ) + 1) (by norm_num) r0 n 0 (by norm_num) (by
        push_cast; rw [← sub_nonneg]; ring_nf; positivity)
      simpa using this)
  have tn : ‖t‖ ≤ 2 := by
    rw [ht, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2), sq_nonneg (Real.cos (θ / 2))]
  rw [e]
  refine (badd a (bK tn (pow_nm h 2) (by norm_num)) (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  have r2 : r ^ 2 ≤ β := by nlinarith [s.rle]
  have r3 : r ^ 2 * β ≤ β := mul_le_of_le_one_left b0.le (r2.trans h1)
  norm_num; linarith
theorem St.qq_near (s : St θ q φ r β) (h : Adapted (mm (ka θ) (mu θ) φ) (CC (mu θ) φ) r (1 / 8)) :
    nm r (QQ (ka θ) (mu θ) φ (dd (dd q)) - K ((4 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ)) ≤ ENNReal.ofReal (2 * β) := by
  have r0 := s.rpos
  have o := mm_ord (κ := ka θ) (μ := mu θ) s.ord
  have e2 : dd (dd (q0 θ)) = PowerSeries.C ((4 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) * 1 := by
    ext i
    rw [coeff_dd, coeff_dd, coeff_q0, mul_one, PowerSeries.coeff_C]
    rcases i with _ | i
    · simp; ring
    · simp
  have e : QQ (ka θ) (mu θ) φ (dd (dd q)) - K ((4 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) =
      comp (dd (dd (q - q0 θ))) (mm (ka θ) (mu θ) φ) := by
    have : dd (dd q) = dd (dd (q - q0 θ)) + dd (dd (q0 θ)) := by rw [← dd_add, ← dd_add, sub_add_cancel]
    rw [QQ, this, comp_add o, e2, comp_smul o, comp_one o]; ring
  rw [e]
  refine (comp_nm h _).trans ?_
  rw [dd_sum, dd_sum]
  exact (s.psum _ (by positivity) (c2_le r0)).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp)))

private theorem ka_sq (hθ : Real.cos (θ / 2) ≠ 0) :
    ka θ / 2 * (ka θ / 2) * ((4 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) + 1 / 2 * (1 / 2) = ka θ ^ 2 := by
  have c0 : ((Real.cos (θ / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hθ
  have e : ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 + ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq (θ / 2)
  rw [ka]; push_cast at c0 e ⊢; field_simp; linear_combination 4 * e
/-- h is close to h₀. -/
theorem St.h_near (s : St θ q φ r β) (hθ : Real.cos (θ / 2) ≠ 0) (hb : β ≤ 1 / 1040)
    (h : Adapted (mm (ka θ) (mu θ) φ) (CC (mu θ) φ) r (1 / 8)) :
    nm r (hh (ka θ) (mu θ) q φ - K (ka θ ^ 2)) ≤ ENNReal.ofReal ((131 * ‖ka θ‖ ^ 2 + 40) * β) := by
  have b0 := s.bpos
  have nC : nm r (CC (mu θ) φ - 1) ≤ ENNReal.ofReal (130 * β) := (nm_le_wn r _).trans (s.C_wn hb)
  have nC2 : nm r (CC (mu θ) φ) ≤ ENNReal.ofReal 2 := by
    rw [← K_one] at nC
    exact (bnear nC (by positivity)).trans (ENNReal.ofReal_le_ofReal (by rw [norm_one]; linarith))
  set S : ℂ := ((4 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) with hS
  have Sn : ‖S‖ ≤ 4 := by
    rw [hS, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2), sq_nonneg (Real.cos (θ / 2))]
  have a := badd (bmul (s.qq_near h) nC2 (by positivity)) (bK Sn nC (by norm_num)) (by positivity) (by positivity)
  have b := badd (bmul (s.q_near (by linarith) h) nC2 (by positivity)) nC (by positivity) (by positivity)
  have e : hh (ka θ) (mu θ) q φ - K (ka θ ^ 2) = rot (mu θ) (K (ka θ / 2 * (ka θ / 2)) *
      ((QQ (ka θ) (mu θ) φ (dd (dd q)) - K S) * CC (mu θ) φ + K S * (CC (mu θ) φ - 1)) + K (1 / 2 * (1 / 2)) *
      ((QQ (ka θ) (mu θ) φ q - 1) * CC (mu θ) φ + (CC (mu θ) φ - 1))) := by
    rw [← rot_K (lam := mu θ) (ka θ ^ 2), hh, ← (hom_rot mu_ne).sub]; congr 1
    rw [← ka_sq hθ, Hab, kk, ll, show ∀ a b : ℂ, K (a + b) = K a + K b from fun a b => by simp [K], ← K_mul _ S, K_mul (ka θ / 2), K_mul (1 / 2)]
    rw [← K_mul (ka θ / 2)]; ring
  rw [e]
  refine (nm_rot r mu_norm _).trans ((badd (bK (x := ‖ka θ‖ ^ 2 / 4) (by simp; apply le_of_eq; ring) a (by positivity))
    (bK (x := 1 / 4) (by norm_num) b (by positivity)) (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
  nlinarith [sq_nonneg ‖ka θ‖]
theorem St.om_near (s : St θ q φ r β) (hθ : Real.cos (θ / 2) ≠ 0) (hb : β ≤ 1 / 1040)
    (h : Adapted (mm (ka θ) (mu θ) φ) (CC (mu θ) φ) r (1 / 8)) :
    nm r (Wr (mu θ * mu θ) (hh (ka θ) (mu θ) q φ) (dz φ) (dw φ) - K (om0 θ)) ≤
      ENNReal.ofReal ((1054 * ‖ka θ‖ ^ 2 + 320) * β) := by
  have b0 := s.bpos
  set l := mu θ * mu θ with hl
  have l0 : l ≠ 0 := mul_ne_zero mu_ne mu_ne
  have ln : ‖l‖ = 1 := by rw [hl, norm_mul, mu_norm, one_mul]
  have li : ‖l⁻¹‖ = 1 := by rw [norm_inv, ln, inv_one]
  have R : ∀ F : DS, rot l F - 1 = rot l (F - 1) := fun F => by rw [(hom_rot l0).sub, rot_one]
  have two : ∀ F : DS, nm r (F - 1) ≤ ENNReal.ofReal β → nm r F ≤ ENNReal.ofReal 2 := fun F hF => by
    rw [← K_one] at hF
    exact (bnear hF b0.le).trans (ENNReal.ofReal_le_ofReal (by rw [norm_one]; linarith))
  have pr : ∀ F G : DS, nm r (F - 1) ≤ ENNReal.ofReal β → nm r (G - 1) ≤ ENNReal.ofReal β → nm r (F * G - 1) ≤ ENNReal.ofReal (3 * β) :=
    fun F G hF hG => by
      rw [show F * G - 1 = (F - 1) * G + (G - 1) by ring]
      exact (badd (bmul hF (two G hG) b0.le) hG (by positivity) b0.le).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have z' : nm r (rot l (dz φ) - 1) ≤ ENNReal.ofReal β := by rw [R]; exact (nm_rot r ln _).trans s.z_near
  have w' : nm r (rot l (dw φ) - 1) ≤ ENNReal.ofReal β := by rw [R]; exact (nm_rot r ln _).trans s.w_near
  set T := K l⁻¹ * (dz φ * rot l (dw φ)) - K l * (rot l (dz φ) * dw φ) with hT
  have hd : ∀ a b : ℂ, K (a - b) = K a - K b := fun a b => by simp [K]
  have nT : nm r (T - K (l⁻¹ - l)) ≤ ENNReal.ofReal (6 * β) := by
    rw [show T - K (l⁻¹ - l) = K l⁻¹ * (dz φ * rot l (dw φ) - 1) - K l * (rot l (dz φ) * dw φ - 1) by rw [hT, hd]; ring]
    exact (bsub (bK li.le (pr _ _ s.z_near w') zero_le_one) (bK ln.le (pr _ _ z' s.w_near) zero_le_one)
      (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have nT2 : nm r T ≤ ENNReal.ofReal 3 := (bnear nT (by positivity)).trans (ENNReal.ofReal_le_ofReal (by
    have := norm_sub_le l⁻¹ l; rw [li, ln] at this; linarith))
  have e : Wr l (hh (ka θ) (mu θ) q φ) (dz φ) (dw φ) - K (om0 θ) =
      (hh (ka θ) (mu θ) q φ - K (ka θ ^ 2)) * T + K (ka θ ^ 2) * (T - K (l⁻¹ - l)) := by
    rw [Wr, om0, ← hl, ← K_mul (ka θ ^ 2), ← hT]; ring
  rw [e]
  refine (badd (bmul (s.h_near hθ hb h) nT2 (by positivity)) (bK (x := ‖ka θ‖ ^ 2) (by simp) nT (by positivity))
    (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith [sq_nonneg ‖ka θ‖, mul_nonneg (sq_nonneg ‖ka θ‖) b0.le]

/-- **Lemma 4.3.** -/
theorem conseq (hθ : Real.cos (θ / 2) ≠ 0) (hω : om0 θ ≠ 0) :
    ∃ C b : ℝ, 1 ≤ C ∧ 0 < b ∧ b ≤ 1 / 2 ∧ ∀ (q : PowerSeries ℂ) (φ : DS) (r β : ℝ), St θ q φ r β → β ≤ 2 * b →
      Conseq θ q φ r β C := by
  set k := ‖ka θ‖ with hk
  have k0 : 0 < k := norm_pos_iff.mpr (ka_ne hθ)
  have w0 : 0 < ‖om0 θ‖ := norm_pos_iff.mpr hω
  refine ⟨18, min (1 / 2080) (min (1 / (16 * k)) (‖om0 θ‖ / (4 * (1054 * k ^ 2 + 320)))), by norm_num, by positivity,
    (min_le_left _ _).trans (by norm_num), fun q φ r β s hβ => ?_⟩
  have b1 : β ≤ 1 / 1040 := by linarith [min_le_left (1 / 2080 : ℝ) (min (1 / (16 * k)) (‖om0 θ‖ / (4 * (1054 * k ^ 2 + 320))))]
  have b2 : β ≤ 2 * (1 / (16 * k)) := hβ.trans (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _))
  have b3 : β ≤ 2 * (‖om0 θ‖ / (4 * (1054 * k ^ 2 + 320))) := hβ.trans (by gcongr; exact (min_le_right _ _).trans (min_le_right _ _))
  have h1 : β ≤ 1 := b1.trans (by norm_num)
  have h : Adapted (mm (ka θ) (mu θ) φ) (CC (mu θ) φ) r (1 / 8) := s.adapt hθ b1 <| by
    calc _ ≤ k * (2 * (1 / (16 * k))) := by gcongr
      _ = _ := by field_simp; norm_num
  exact {
    ad := h
    d1 := (nm_le_wn r _).trans ((s.d_wn h1).trans (ENNReal.ofReal_le_ofReal (by linarith)))
    fz := s.z_near
    fw := s.w_near
    q0' := (comp_nm h q).trans (s.c0 h1)
    q1 := (comp_nm h _).trans (s.c1 h1)
    q2 := (comp_nm h _).trans (s.c2 h1)
    rem0 := fun hϱ hy hr oη nη => taylor_two h hϱ hy hr oη nη q (s.c3 h1)
    rem1 := fun hϱ hy hr oη nη => taylor_two h hϱ hy hr oη nη (dd q) (s.c4 h1)
    om := (s.om_near hθ b1 h).trans (ENNReal.ofReal_le_ofReal (by
      calc _ ≤ (1054 * k ^ 2 + 320) * (2 * (‖om0 θ‖ / (4 * (1054 * k ^ 2 + 320)))) := by gcongr
        _ = _ := by field_simp; norm_num)) }

end Treschev
