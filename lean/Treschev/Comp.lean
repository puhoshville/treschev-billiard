import Treschev.Inner
set_option linter.deprecated false

/-! Composition q∘G of a one-variable series with a double series, chain rule, Taylor formula with remainder. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-- d/dX -/
noncomputable def dd (c : PowerSeries ℂ) : PowerSeries ℂ := PowerSeries.derivative c
theorem coeff_dd (c : PowerSeries ℂ) (n : ℕ) : coeff n (dd c) = coeff (n + 1) c * ((n : ℂ) + 1) := by
  unfold dd; rw [PowerSeries.coeff_derivative]

noncomputable def comp (c : PowerSeries ℂ) (G : DS) : DS :=
  ofCf fun p => ∑ i ∈ range (p.1 + p.2 + 1), coeff i c * cf (G ^ i) p
noncomputable def part (D : ℕ) (c : PowerSeries ℂ) (G : DS) : DS := ∑ i ∈ range D, K (coeff i c) * G ^ i

theorem cf_part (D c G p) : cf (part D c G) p = ∑ i ∈ range D, coeff i c * cf (G ^ i) p := by
  rw [part, cf_sum]; exact sum_congr rfl fun i _ => cf_K_mul _ _ _

theorem eq_of_ord {F G : DS} (h : ∀ D, Ord D (F - G)) : F = G := ext_cf fun p => by
  have := h (p.1 + p.2 + 1) p (by omega); rwa [cf_sub, sub_eq_zero] at this
theorem Ord.symm {D} {F G : DS} (h : Ord D (F - G)) : Ord D (G - F) := fun p hp => by
  have := h p hp; rw [cf_sub] at this ⊢; rw [← neg_sub, this, neg_zero]
theorem Ord.trans {D} {F G H : DS} (h : Ord D (F - G)) (h' : Ord D (G - H)) : Ord D (F - H) := by
  have := h.add h'; rwa [sub_add_sub_cancel] at this
theorem Ord.mulr {D} {F : DS} (h : Ord D F) (G : DS) : Ord D (F * G) := by
  have := h.mul (Ord.zero G); rwa [add_zero] at this
theorem Ord.mull {D} {F : DS} (h : Ord D F) (G : DS) : Ord D (G * F) := by rw [mul_comm]; exact h.mulr G
theorem Ord.congr_mul {D} {F F' G G' : DS} (h : Ord D (F - F')) (h' : Ord D (G - G')) : Ord D (F * G - F' * G') := by
  have := (h.mulr G).add (h'.mull F'); rwa [show (F - F') * G + F' * (G - G') = F * G - F' * G' by ring] at this

variable {G : DS} (hG : Ord 1 G)
include hG

theorem comp_part (c) (D : ℕ) : Ord D (comp c G - part D c G) := fun p hp => by
  rw [cf_sub, cf_part, comp, cf_ofCf, sub_eq_zero]
  refine sum_subset (range_subset_range.mpr hp) fun i _ hi => ?_
  rw [hG.pow i p (by simpa using hi), mul_zero]

theorem comp_uniq (c) {F : DS} (h : ∀ D, Ord D (F - part D c G)) : F = comp c G :=
  eq_of_ord fun D => (h D).trans (comp_part hG c D).symm

omit hG in
theorem comp_add (a b) : comp (a + b) G = comp a G + comp b G := ext_cf fun p => by
  simp only [comp, cf_add, cf_ofCf, map_add, add_mul, sum_add_distrib]
omit hG in
theorem comp_smul (t : ℂ) (a) : comp (PowerSeries.C t * a) G = K t * comp a G := ext_cf fun p => by
  simp only [comp, cf_K_mul, cf_ofCf, PowerSeries.coeff_C_mul, mul_sum, mul_assoc]
theorem comp_one : comp 1 G = 1 := by
  refine (comp_uniq hG 1 fun D => ?_).symm
  rcases D with _ | D
  · exact Ord.zero _
  · have : part (D + 1) 1 G = 1 := by
      rw [part, sum_eq_single 0 (fun i _ h => by rw [PowerSeries.coeff_one, if_neg h]; simp [K]) (by simp)]
      simp [K]
    rw [this, sub_self]; intro p _; simp

theorem comp_mul (a b) : comp (a * b) G = comp a G * comp b G := by
  refine (comp_uniq hG _ fun D => ((comp_part hG a D).congr_mul (comp_part hG b D)).trans ?_).symm
  set f : ℂ →+* DS := (PowerSeries.C (R := PowerSeries ℂ)).comp (PowerSeries.C (R := ℂ)) with hf
  have e : ∀ c, part D c G = Polynomial.eval₂ f G (trunc D c) := fun c => by
    rw [eval₂_trunc_eq_sum_range]; rfl
  rw [e, e, e, ← Polynomial.eval₂_mul, ← Polynomial.eval₂_sub]
  obtain ⟨Q, hQ⟩ : Polynomial.X ^ D ∣ trunc D a * trunc D b - trunc D (a * b) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, coeff_trunc, if_pos hd, PowerSeries.coeff_mul, sub_eq_zero]
    refine sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_trunc, coeff_trunc, if_pos (by omega), if_pos (by omega)]
  rw [hQ, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  exact (hG.pow D).mulr _

theorem comp_pow (a) (n : ℕ) : comp (a ^ n) G = comp a G ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, comp_one hG]
  | succ n ih => rw [pow_succ, pow_succ, comp_mul hG, ih]

theorem comp_ord (a) (h : coeff 0 a = 0) : Ord 1 (comp a G) := fun p hp => by
  have hp0 : p.1 + p.2 = 0 := by omega
  simp [comp, cf_ofCf, hp0, h]

theorem comp_subst (a v : PowerSeries ℂ) (hv : coeff 0 v = 0) : comp (a.subst v) G = comp a (comp v G) := by
  have hs : HasSubst v := HasSubst.of_constantCoeff_zero' (by simpa using hv)
  refine (comp_uniq (comp_ord hG v hv) a fun D => fun p hp => ?_)
  have vX : ∀ i N, N < i → coeff N (v ^ i) = 0 := fun i N h => by
    have : (X : PowerSeries ℂ) ^ i ∣ v ^ i := pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simpa using hv)) i
    exact X_pow_dvd_iff.mp this N h
  have hc : ∀ N, N < D → coeff N (a.subst v) = ∑ i ∈ range D, coeff i a * coeff N (v ^ i) := fun N hN => by
    rw [coeff_subst' hs, finsum_eq_sum_of_support_subset (s := range D)]
    · simp
    · intro i hi
      by_contra hh
      exact hi (by simp only [vX i N (by simp at hh; omega), smul_zero])
  have a1 := comp_part hG (a.subst v) D p hp
  rw [cf_sub, sub_eq_zero] at a1
  rw [cf_sub, a1, cf_part, cf_part, sub_eq_zero, sum_congr rfl (fun N hN => by rw [hc N (mem_range.mp hN), sum_mul]), sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have a2 := comp_part hG (v ^ i) D p hp
  rw [cf_sub, sub_eq_zero, comp_pow hG, cf_part] at a2
  rw [a2, mul_sum]; exact sum_congr rfl fun N _ => by ring

/-- Chain rule for any formal derivation. -/
theorem comp_deriv (D : DS → DS) (hadd : ∀ F H, D (F + H) = D F + D H) (hmul : ∀ F H, D (F * H) = D F * H + F * D H)
    (hK : ∀ c F, D (K c * F) = K c * D F) (hord : ∀ n F, Ord (n + 1) F → Ord n (D F)) (c) :
    D (comp c G) = comp (dd c) G * D G := by
  have h1 : D 1 = 0 := by have := hmul 1 1; simpa using this
  have h0 : D 0 = 0 := by have := hadd 0 0; simpa using this
  have hsub : ∀ F H, D (F - H) = D F - D H := fun F H => by
    have := hadd (F - H) H; rw [sub_add_cancel] at this; rw [this]; ring
  have hsum : ∀ (n : ℕ) (f : ℕ → DS), D (∑ i ∈ range n, f i) = ∑ i ∈ range n, D (f i) := fun n f => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [sum_range_succ, sum_range_succ, hadd, ih]
  have hp : ∀ i : ℕ, D (G ^ (i + 1)) = K ((i : ℂ) + 1) * G ^ i * D G := fun i => by
    induction i with
    | zero => simp [K]
    | succ i ih =>
      have : K (((i + 1 : ℕ) : ℂ) + 1) = K ((i : ℂ) + 1) + 1 := by simp [K]
      rw [pow_succ, hmul, ih, this]; ring
  refine eq_of_ord fun n => ?_
  have a := hord n _ (comp_part hG c (n + 1))
  rw [hsub] at a
  refine a.trans ?_
  have : D (part (n + 1) c G) = part n (dd c) G * D G := by
    rw [part, hsum, sum_range_succ', part, sum_mul]
    rw [show D (K (coeff 0 c) * G ^ 0) = 0 by rw [pow_zero, hK, h1, mul_zero], add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [hK, hp, coeff_dd, ← K_mul]; ring
  rw [this]
  exact ((comp_part hG _ n).symm.congr_mul (by rw [sub_self]; intro p _; simp))

/-- Any ring endomorphism acting on coefficients (rotation, swap) commutes with composition. -/
theorem comp_hom (T : DS → DS) (hadd : ∀ F H, T (F + H) = T F + T H) (hmul : ∀ F H, T (F * H) = T F * T H)
    (hK : ∀ c F, T (K c * F) = K c * T F) (h1 : T 1 = 1) (hord : ∀ n F, Ord n F → Ord n (T F)) (c) :
    T (comp c G) = comp c (T G) := by
  have h0 : T 0 = 0 := by have := hadd 0 0; simpa using this
  have hsub : ∀ F H, T (F - H) = T F - T H := fun F H => by
    have := hadd (F - H) H; rw [sub_add_cancel] at this; rw [this]; ring
  have hp : ∀ i : ℕ, T (G ^ i) = T G ^ i := fun i => by
    induction i with
    | zero => simpa using h1
    | succ i ih => rw [pow_succ, hmul, ih, pow_succ]
  have hpart : ∀ n, T (part n c G) = part n c (T G) := fun n => by
    unfold part
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [sum_range_succ, sum_range_succ, hadd, ih, hK, hp]
  refine comp_uniq (hord 1 G hG) c fun D => ?_
  have := hord D _ (comp_part hG c D)
  rwa [hsub, hpart] at this

/-! ### Taylor formula -/
noncomputable def tay (c : PowerSeries ℂ) (G μ : DS) (k : ℕ) : DS :=
  K ((k.factorial : ℂ)⁻¹) * comp (dd^[k] c) G * μ ^ k

omit hG in
theorem coeff_iter (c : PowerSeries ℂ) (k i : ℕ) :
    coeff i (dd^[k] c) = (k.factorial : ℂ) * ((i + k).choose k : ℂ) * coeff (i + k) c := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_dd, ih, show i + 1 + k = i + (k + 1) by ring]
    have h2 := Nat.choose_succ_right_eq (i + (k + 1)) k
    rw [show i + (k + 1) - k = i + 1 by omega] at h2
    have h3 : (((i + (k + 1)).choose (k + 1) : ℕ) : ℂ) * ((k : ℂ) + 1) = ((i + (k + 1)).choose k : ℕ) * ((i : ℂ) + 1) := by
      exact_mod_cast h2
    rw [Nat.factorial_succ]; push_cast
    linear_combination (-(k.factorial : ℂ) * coeff (i + (k + 1)) c) * h3

omit hG in
theorem tay_part_eq (μ : DS) (c) (k M : ℕ) : K ((k.factorial : ℂ)⁻¹) * part M (dd^[k] c) G * μ ^ k =
    ∑ i ∈ range M, K (((i + k).choose k : ℂ) * coeff (i + k) c) * G ^ i * μ ^ k := by
  rw [part, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have e : (k.factorial : ℂ)⁻¹ * ((k.factorial : ℂ) * ((i + k).choose k : ℂ) * coeff (i + k) c) =
      ((i + k).choose k : ℂ) * coeff (i + k) c := by field_simp
  rw [coeff_iter, ← mul_assoc (K _), K_mul, e]

theorem tay_part {μ : DS} (hμ : Ord 1 μ) (c) (k n : ℕ) (hk : k < n) : Ord n (tay c G μ k -
    ∑ i ∈ range (n - k), K (((i + k).choose k : ℂ) * coeff (i + k) c) * G ^ i * μ ^ k) := by
  have a := ((comp_part hG (dd^[k] c) (n - k)).mull (K ((k.factorial : ℂ)⁻¹))).mul (hμ.pow k)
  rw [show n - k + k = n by omega] at a
  rw [← tay_part_eq, tay, ← sub_mul, ← mul_sub]; exact a

omit hG in
theorem binom_sum (μ : DS) (c) (n : ℕ) : part n c (G + μ) =
    ∑ k ∈ range n, ∑ i ∈ range (n - k), K (((i + k).choose k : ℂ) * coeff (i + k) c) * G ^ i * μ ^ k := by
  have e : ∀ N, K (coeff N c) * (G + μ) ^ N = ∑ m ∈ antidiagonal N,
      K (((m.1 + m.2).choose m.2 : ℂ) * coeff (m.1 + m.2) c) * G ^ m.1 * μ ^ m.2 := fun N => by
    rw [(Commute.all G μ).add_pow', mul_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hm
    have h1 : (((m.1 + m.2).choose m.2 : ℕ) : DS) = K ((m.1 + m.2).choose m.2 : ℂ) := by simp [K]
    rw [← hm, ← K_mul, ← h1, Nat.choose_symm_add, nsmul_eq_mul]; ring
  rw [part, sum_congr rfl (fun N _ => e N), sum_sigma', sum_sigma']
  refine sum_bij' (fun s _ => ⟨s.2.2, s.2.1⟩) (fun s _ => ⟨s.2 + s.1, (s.2, s.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨N, a, b⟩ h; simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at h ⊢; omega
  · rintro ⟨k, i⟩ h
    have h1 : k < n := mem_range.mp (mem_sigma.mp h).1
    have h2 : i < n - k := mem_range.mp (mem_sigma.mp h).2
    exact mem_sigma.mpr ⟨mem_range.mpr (show i + k < n by omega), HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
  · rintro ⟨N, a, b⟩ h
    simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨_, rfl⟩ := h; rfl
  · rintro ⟨k, i⟩ _; rfl
  · rintro ⟨N, a, b⟩ _; rfl

theorem taylor {μ : DS} (hμ : Ord 1 μ) (c) (n : ℕ) :
    Ord n (comp c (G + μ) - ∑ k ∈ range n, tay c G μ k) := by
  have a := comp_part (hG.add hμ) c n
  rw [binom_sum] at a
  refine a.trans (Ord.symm ?_)
  rw [← sum_sub_distrib]
  exact Ord.sum _ _ fun k hk => tay_part hG hμ c k n (mem_range.mp hk)
omit hG

theorem comp_norm (r : ℝ) (c) (G : DS) : nm r (comp c G) ≤ ∑' i, ‖coeff i c‖ₑ * nm r (G ^ i) := by
  unfold nm
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [comp, cf_ofCf]
  refine (mul_le_mul' (enorm_sum_le _ _) le_rfl).trans ?_
  rw [sum_mul]
  refine le_trans (sum_le_sum fun i _ => ?_) (ENNReal.sum_le_tsum (range (p.1 + p.2 + 1)))
  rw [enorm_mul, mul_assoc]

/-- A bound for a degreewise finite series of double series. -/
theorem ser_bound (r : ℝ) (F : DS) (T : ℕ → DS) (h : ∀ n, Ord n (F - ∑ k ∈ range n, T k)) : nm r F ≤ ∑' k, nm r (T k) := by
  unfold nm; rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun p => ?_
  have := h (p.1 + p.2 + 1) p (by omega)
  rw [cf_sub, sub_eq_zero, cf_sum] at this
  rw [this, ENNReal.tsum_mul_right]
  gcongr
  exact (enorm_sum_le _ _).trans (ENNReal.sum_le_tsum _)

/-- Uniform bounds for all derivatives of c at G. -/
def Tay (r A R : ℝ) (c : PowerSeries ℂ) (G : DS) : Prop :=
  ∀ k, nm r (comp (dd^[k] c) G) ≤ ENNReal.ofReal (A * k.factorial / R ^ k)

theorem Tay.deriv {r A R : ℝ} {c} (hA : 0 ≤ A) (hR : 0 < R) (h : Tay r A R c G) :
    Tay r (A / R) (R / 2) (dd c) G := fun k => by
  have := h (k + 1)
  rw [Function.iterate_succ_apply] at this
  refine this.trans (ENNReal.ofReal_le_ofReal ?_)
  have k2 : ((k : ℝ) + 1) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  rw [Nat.factorial_succ]; push_cast
  calc A * (((k : ℝ) + 1) * k.factorial) / R ^ (k + 1) ≤ A * (2 ^ k * k.factorial) / R ^ (k + 1) := by gcongr
    _ = _ := by rw [div_pow, pow_succ]; field_simp

/-- **Taylor remainder** of order m. -/
theorem taylor_bound {r A R y : ℝ} {c} {μ : DS} (hG : Ord 1 G) (hμ : Ord 1 μ) (hA : 0 ≤ A) (hR : 0 < R)
    (h : Tay r A R c G) (hy : 0 ≤ y) (hn : nm r μ ≤ ENNReal.ofReal y) (hy2 : y ≤ R / 2) (m : ℕ) :
    nm r (comp c (G + μ) - ∑ k ∈ range m, tay c G μ k) ≤ ENNReal.ofReal (2 * A * (y / R) ^ m) := by
  have np : ∀ k, nm r (μ ^ k) ≤ ENNReal.ofReal (y ^ k) := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, ← K_one, nm_K]; simp
    | succ k ih => rw [pow_succ, pow_succ]; exact bmul ih hn (by positivity)
  have nt : ∀ k, nm r (tay c G μ k) ≤ ENNReal.ofReal (A * (y / R) ^ k) := fun k => by
    have f0 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    refine (bmul (bK (x := (k.factorial : ℝ)⁻¹) (by simp) (h k) (by positivity)) (np k) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [div_pow]; field_simp
  have z0 : 0 ≤ y / R := by positivity
  have z1 : y / R ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith
  refine (ser_bound r _ (fun k => tay c G μ (k + m)) fun n => ?_).trans ?_
  · have := (taylor hG hμ c (n + m)).mono (show n ≤ n + m by omega)
    rw [add_comm n m, sum_range_add] at this
    simp only [add_comm m] at this
    rwa [← sub_sub] at this
  · refine (ENNReal.tsum_le_tsum fun k => (nt (k + m)).trans (ENNReal.ofReal_le_ofReal
      (show A * (y / R) ^ (k + m) ≤ A * (y / R) ^ m * (1 / 2) ^ k by
        rw [pow_add]; have := pow_le_pow_left₀ z0 z1 k
        calc _ = A * (y / R) ^ m * (y / R) ^ k := by ring
          _ ≤ _ := by gcongr))).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _), tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    congr 1; ring

end Treschev
