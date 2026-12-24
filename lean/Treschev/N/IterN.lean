import Treschev.N.StartG
import Treschev.N.LimN
/-! # n dimensions: all steps, the limit -/
open Finset MvPowerSeries Filter Topology
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- F is recovered from F∘v on a ball that does not depend on the step -/
theorem F_radius [Nonempty ι] (p : Par ι) {R : ℝ} (R0 : 0 < R) (R1 : R ≤ 1) : ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ≥0∞) (F : Ser ι) (φ : ι → Ser (ι ⊕ ι)), Good p R a F φ → a ≤ p.a0 →
    ∀ Q : Ser ι, nc (Wn r) Q ≤ tt ι * nc (Wn R) (subst (vv p.mz φ) Q) := by
  set k := k4 p 1 (R / 2) * (2 * (Fintype.card ι * (ENNReal.ofReal 1 * p.cJ)))
  have kt : k ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top p.cJ_fin)))
  obtain ⟨r, h1, r0⟩ := ((lin_small kt one_ne_zero one_ne_zero).and self_mem_nhdsWithin).exists
  have r0 : 0 < r := r0
  refine ⟨r, r0, fun a F φ G ha Q => ?_⟩
  have hP := isW_one (ι := ι) r0.le
  obtain ⟨J, hJ, nJ⟩ := G.J R0 ha
  have v0 := vv0 p.mz G.h0
  obtain ⟨η, e0, -, e2, e3, -⟩ := imp p (P := Wn r) hP (z := fun _ => 0) (fun _ => map_zero _) (ρ := R) (δ := R / 2) (L := 1) (by positivity) (by linarith) (by linarith) le_rfl
    (fun N => by
      by_cases hN : N = 0
      · subst hN
        simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, prod_const_one]
        rw [show nc (Wn r) (1 : Ser ι) = 1 from nc_one hP, ENNReal.ofReal_one, one_mul, Wn, W_zero, ENNReal.ofReal_one]
      · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hN
        rw [prod_eq_zero (mem_univ i) (zero_pow hi), nc_zero]; exact zero_le)
    (vv p.mz φ) J hJ (fun l => v_bound G R1 ha (δ := R / 4) (by positivity) (by linarith) l) (fun i l => (Wn_mono (by linarith) (by linarith) _).trans (nJ i l)) X (fun i => constantCoeff_X i)
    (A := ENNReal.ofReal r) (fun i => (nWn r0.le _).trans (nc_X r i).le)
    (by
      refine le_trans (le_of_eq ?_) h1
      simp only [k, k4]; ring)
  have hη : HasSubst ((fun _ => 0) + η : ι → Ser ι) := hasSubst_of_constantCoeff_zero fun i => by rw [Pi.add_apply, map_add, map_zero, e0, add_zero]
  have := e3 (subst (vv p.mz φ) Q)
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero v0) hη, show (fun l => subst ((fun _ => 0) + η) (vv p.mz φ l)) = X from funext fun l => by
    rw [e2]
    have : subst (fun _ : ι => (0 : Ser ι)) (vv p.mz φ l) = 0 := by
      have := subst_zero_of_constantCoeff_zero (σ := ι) (τ := ι) (S := ℂ) (v0 l); exact this
    rw [this, zero_add], subst_self, ENNReal.ofReal_one, one_mul] at this
  exact this

/-- **All steps.** If the start is good enough, the iteration converges to an exact solution. -/
theorem iterate [Nonempty ι] (p : Par ι) : ∃ (C : ℝ) (m : ℕ), 1 ≤ C ∧ ∀ (ρ a e : ℝ) (F : Ser ι) (φ : ι → Ser (ι ⊕ ι)), 0 < ρ → ρ ≤ 1 → 0 ≤ a → 0 ≤ e →
    Good p ρ (ENNReal.ofReal a) F φ → (∀ i, nc (Wb ρ) (Err p.lz (SF F) φ i) ≤ ENNReal.ofReal e) → (∀ i, Eqn 3 (Err p.lz (SF F) φ i) 0) →
    (∀ i, Eqn 3 (φ i) (X (Sum.inl i) + X (Sum.inr i))) → C * ρ⁻¹ ^ m * e ≤ 1 / 2 ^ (m + 1) → ENNReal.ofReal (a + 2 * (C * ρ⁻¹ ^ m * e)) ≤ p.a0 →
    ∃ (F' : Ser ι) (φ' : ι → Ser (ι ⊕ ι)) (r : ℝ), 0 < r ∧ nc (Wn r) F' ≠ ⊤ ∧ (∀ i, nc (Wb r) (φ' i) ≠ ⊤) ∧ (∀ i, Err p.lz (SF F') φ' i = 0) ∧ Sqr F' ∧ Sm φ' ∧
      (∀ i, Eqn 3 (φ' i) (X (Sum.inl i) + X (Sum.inr i))) ∧ constantCoeff F' = p.F0 := by
  obtain ⟨C0, hC0, m, hB⟩ := (ff_big p).real
  set κ := kap p
  have κ1 : 1 ≤ κ := by simp only [κ, kap]; have : (0 : ℝ) ≤ p.T := Nat.cast_nonneg _; have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _; linarith
  refine ⟨C0 * (4 * κ) ^ m, m, one_le_mul_of_one_le_of_one_le hC0 (one_le_pow₀ (by linarith)), fun ρ a e F φ ρ0 ρ1 a0 e0 G hE o3 nm hη ha => ?_⟩
  set η := C0 * (4 * κ) ^ m * ρ⁻¹ ^ m * e
  have η0 : 0 ≤ η := by positivity
  set δ : ℕ → ℝ := fun k => ρ / (4 * κ) * (1 / 2) ^ k
  set Rk : ℕ → ℝ := fun k => ρ / 2 + ρ / 2 * (1 / 2) ^ k
  set ak : ℕ → ℝ := fun k => a + η * (2 - 2 * (1 / 2) ^ k)
  set ek : ℕ → ℝ := fun k => e * (1 / 2 ^ (m + 1)) ^ k
  have hk0 : ∀ k, (0 : ℝ) < (1 / 2) ^ k := fun k => by positivity
  have hk1 : ∀ k, ((1 : ℝ) / 2) ^ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have δ0 : ∀ k, 0 < δ k := fun k => by positivity
  have δ1 : ∀ k, δ k ≤ 1 := fun k => by
    calc δ k ≤ ρ / (4 * κ) * 1 := mul_le_mul_of_nonneg_left (hk1 k) (by positivity)
      _ ≤ 1 := by rw [mul_one, div_le_one (by positivity)]; linarith
  have κδ : ∀ k, κ * δ k = ρ / 4 * (1 / 2) ^ k := fun k => by simp only [δ]; field_simp
  have Rs : ∀ k, Rk k - κ * δ k = Rk (k + 1) := fun k => by rw [κδ]; simp only [Rk]; rw [pow_succ]; ring
  have R2 : ∀ k, ρ / 2 ≤ Rk k := fun k => by simp only [Rk]; have := hk0 k; nlinarith
  have R1 : ∀ k, Rk k ≤ 1 := fun k => by simp only [Rk]; have := hk1 k; nlinarith
  have dr : ∀ k, κ * δ k < Rk k := fun k => by have := R2 (k + 1); have := Rs k; linarith
  have ak0 : ∀ k, 0 ≤ ak k := fun k => by
    have := mul_nonneg η0 (show (0 : ℝ) ≤ 2 - 2 * (1 / 2) ^ k by linarith [hk1 k]); simp only [ak]; linarith
  have akl : ∀ k, ENNReal.ofReal (ak k) ≤ p.a0 := fun k => (ENNReal.ofReal_le_ofReal (by
    simp only [ak]; have := mul_nonneg η0 (hk0 k).le; linarith)).trans ha
  have ek0 : ∀ k, 0 ≤ ek k := fun k => by positivity
  have fe : ∀ k, ff p (δ k) * ENNReal.ofReal (ek k) ≤ ENNReal.ofReal (η * (1 / 2) ^ k) := fun k => by
    have d := δ0 k
    refine (mul_le_mul' (hB _ (δ0 k) (δ1 k)) le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h2 : ((1 : ℝ) / 2) ^ k ≠ 0 := (hk0 k).ne'
    have i1 : (δ k)⁻¹ = (4 * κ) * ρ⁻¹ * 2 ^ k := by simp only [δ]; rw [one_div, inv_pow]; field_simp
    have i2 : ((2 : ℝ) ^ k) ^ m * (1 / 2 ^ (m + 1)) ^ k = (1 / 2) ^ k := by
      rw [← pow_mul, one_div, one_div, inv_pow, inv_pow, ← pow_mul, mul_comm k m, add_mul, one_mul, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    simp only [ek, η]; rw [i1, mul_pow, mul_pow]
    calc _ = C0 * (4 * κ) ^ m * ρ⁻¹ ^ m * e * (((2 : ℝ) ^ k) ^ m * (1 / 2 ^ (m + 1)) ^ k) := by ring
      _ = _ := by rw [i2]
  have η1 : η ≤ 1 := hη.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  let St := Ser ι × (ι → Ser (ι ⊕ ι))
  let Ok : ℕ → St → Prop := fun k x => Good p (Rk k) (ENNReal.ofReal (ak k)) x.1 x.2 ∧ (∀ i, nc (Wb (Rk k)) (Err p.lz (SF x.1) x.2 i) ≤ ENNReal.ofReal (ek k)) ∧
    (∀ i, Eqn 3 (Err p.lz (SF x.1) x.2 i) 0) ∧ ∀ i, Eqn 3 (x.2 i) (X (Sum.inl i) + X (Sum.inr i))
  have step : ∀ k x, Ok k x → ∃ y : St, Ok (k + 1) y ∧ (∀ i, nc (Wb (ρ / 2)) (y.2 i - x.2 i) ≤ ENNReal.ofReal (η * (1 / 2) ^ k)) ∧
      nc (Wn (ρ / 2)) (subst (vv p.mz x.2) (y.1 - x.1)) ≤ ENNReal.ofReal (η * (1 / 2) ^ k) := by
    rintro k ⟨F, φ⟩ ⟨G, hE, o3, nm⟩
    have aa : ENNReal.ofReal (ak k) + ENNReal.ofReal (η * (1 / 2) ^ k) = ENNReal.ofReal (ak (k + 1)) := by
      rw [← ENNReal.ofReal_add (ak0 k) (by positivity)]; congr 1; simp only [ak]; rw [pow_succ]; ring
    obtain ⟨F', φ', G', E', d1, d2, d3⟩ := full_step G (R1 k) (δ0 k) (dr k) hE o3 ((add_le_add le_rfl (fe k)).trans (aa.le.trans (akl (k + 1))))
      ((fe k).trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (mul_le_one₀ η1 (hk0 k).le (hk1 k))))
    have rr : Rk k - kap p * δ k = Rk (k + 1) := Rs k
    rw [rr] at G' E' d1 d2
    obtain ⟨-, d5, d6⟩ := d3 3 o3
    have R0' : (0 : ℝ) ≤ Rk (k + 1) := by have := R2 (k + 1); linarith
    refine ⟨(F', φ'), ⟨G'.mono R0' le_rfl ((add_le_add le_rfl (fe k)).trans aa.le), fun i => (E' i).trans ?_, d6, fun i => (d5 i).trans (nm i)⟩,
      fun i => (Wb_mono (by positivity) (R2 (k + 1)) _).trans ((d1 i).trans (fe k)), (Wn_mono (by positivity) (R2 (k + 1)) _).trans (d2.trans (fe k))⟩
    rw [sq, ← mul_assoc]
    refine (mul_le_mul' (fe k) le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc η * (1 / 2) ^ k * ek k ≤ (1 / 2 ^ (m + 1)) * 1 * ek k := by have := hk0 k; have := hk1 k; have := ek0 k; gcongr
      _ = _ := by simp only [ek]; rw [pow_succ]; ring
  choose! g hg using step
  let s : ℕ → St := fun k => Nat.rec (F, φ) (fun k x => g k x) k
  have sk : ∀ k, Ok k (s k) := fun k => by
    induction k with
    | zero =>
      have r : Rk 0 = ρ := by simp only [Rk]; rw [pow_zero]; ring
      have q : ak 0 = a := by simp only [ak]; rw [pow_zero]; ring
      have q' : ek 0 = e := by simp only [ek]; rw [pow_zero, mul_one]
      change Good p (Rk 0) (ENNReal.ofReal (ak 0)) F φ ∧ (∀ i, nc (Wb (Rk 0)) (Err p.lz (SF F) φ i) ≤ ENNReal.ofReal (ek 0)) ∧ _
      rw [r, q, q']; exact ⟨G, hE, o3, nm⟩
    | succ k ih => exact (hg k _ ih).1
  have r2 : 0 < ρ / 2 := by positivity
  have Gk : ∀ k, Good p (ρ / 2) (ENNReal.ofReal (ak k)) (s k).1 (s k).2 := fun k => (sk k).1.mono r2.le (R2 k) le_rfl
  have dφ : ∀ k i, nc (Wb (ρ / 2)) ((s (k + 1)).2 i - (s k).2 i) ≤ ENNReal.ofReal (η * (1 / 2) ^ k) := fun k => (hg k _ (sk k)).2.1
  have dF : ∀ k, nc (Wn (ρ / 2)) (subst (vv p.mz (s k).2) ((s (k + 1)).1 - (s k).1)) ≤ ENNReal.ofReal (η * (1 / 2) ^ k) := fun k => (hg k _ (sk k)).2.2
  have sm : ∑' k, ENNReal.ofReal (η * (1 / 2) ^ k) ≠ ⊤ :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left η).tsum_ofReal_ne_top
  obtain ⟨r, r0, hr⟩ := F_radius p r2 (by linarith)
  have ttt : tt ι ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨F', cF, bF⟩ := cauchy_lim (P := Wn r) (Wn_ne r0) (fun _ => ENNReal.ofReal_ne_top) (f := fun k => (s k).1) (d := fun k => tt ι * ENNReal.ofReal (η * (1 / 2) ^ k))
    (by rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_ne_top ttt sm) (fun k => (hr _ _ _ (Gk k) (akl k) _).trans (mul_le_mul' le_rfl (dF k))) (M := tt ι * kF p)
    (fun k => (hr _ _ _ (Gk k) (akl k) _).trans (mul_le_mul' le_rfl (nc_near (Gk k) (isW_one r2.le) (Gk k).nF le_rfl (p.a1 (akl k)))))
  choose φ' cφ bφ using fun i => cauchy_lim (P := Wb (ρ / 2)) (Wb_ne r2) (fun _ => ENNReal.ofReal_ne_top) (f := fun k => (s k).2 i) sm (fun k => dφ k i) (M := 1)
    (fun k => ((Gk k).nφ i).trans (p.a1 (akl k)))
  have nm' : ∀ i, Eqn 3 (φ' i) (X (Sum.inl i) + X (Sum.inr i)) := fun i => (cφ i).rel fun k => (sk k).2.2.2 i
  have z' := nm0 nm'
  have cE := fun i => cvg_Err p.lz cF (φ := fun k => (s k).2) (ψ := φ') cφ (fun k => (sk k).1.h0) z' i
  have lim : ∀ {x y : ℕ → ℂ} {l l' : ℂ}, Tendsto x atTop (𝓝 l) → Tendsto y atTop (𝓝 l') → (∀ k, x k = y k) → l = l' := fun h h' e => tendsto_nhds_unique h ((funext e : _ = _) ▸ h')
  refine ⟨F', φ', min r (ρ / 2), lt_min r0 r2, ne_top_of_le_ne_top (ENNReal.mul_ne_top ttt (kF_fin p)) ((Wn_mono (lt_min r0 r2).le (min_le_left _ _) _).trans bF),
    fun i => ne_top_of_le_ne_top ENNReal.one_ne_top ((Wb_mono (lt_min r0 r2).le (min_le_right _ _) _).trans (bφ i)), fun i => ?_, fun N hN => ?_, sm_iff.mpr ⟨fun i q => ?_, fun ε i q => ?_⟩, nm', ?_⟩
  · ext q
    rw [map_zero]
    have h1 : Tendsto (fun k => ‖coeff q (Err p.lz (SF (s k).1) (s k).2 i)‖ₑ * Wb (ρ / 2) q) atTop (𝓝 (‖coeff q (Err p.lz (SF F') φ' i)‖ₑ * Wb (ρ / 2) q)) :=
      ENNReal.Tendsto.mul_const ((continuous_enorm.tendsto _).comp (cE i q)) (Or.inr ENNReal.ofReal_ne_top)
    have h2 : Tendsto (fun k => ENNReal.ofReal (ek k)) atTop (𝓝 0) := by
      have : Tendsto ek atTop (𝓝 (e * 0)) := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by rw [div_lt_one (by positivity)]; exact one_lt_pow₀ (by norm_num) (by omega))).const_mul e
      rw [mul_zero] at this
      have := ENNReal.tendsto_ofReal this; rwa [ENNReal.ofReal_zero] at this
    have := le_of_tendsto_of_tendsto' h1 h2 fun k => (nc_coeff _ q).trans ((Wb_mono r2.le (R2 k) _).trans ((sk k).2.1 i))
    have := (mul_eq_zero.mp (le_antisymm this zero_le)).resolve_right (Wb_ne r2 q)
    simpa using this
  · exact lim (cF N) tendsto_const_nhds fun k => (sk k).1.sq N hN
  · exact lim (cφ i _) (cφ i _) fun k => (sm_iff.mp (sk k).1.sm).1 i q
  · exact lim ((cφ i q).const_mul _) ((cφ i q).const_mul _) fun k => (sm_iff.mp (sk k).1.sm).2 ε i q
  · have := cF 0
    simp only [coeff_zero_eq_constantCoeff_apply] at this
    exact lim this tendsto_const_nhds fun k => (sk k).1.cF

/-- **Existence of a convergent solution.** -/
theorem exists_solution [Nonempty ι] {mu : ι → ℂ} (mn : ∀ i, ‖mu i‖ = 1) {g : ℝ} (g0 : 0 ≤ g) {T : ℕ} (hd : Dio (la mu) g T) :
    ∃ (F : Ser ι) (φ : ι → Ser (ι ⊕ ι)) (r : ℝ), 0 < r ∧ nc (Wn r) F ≠ ⊤ ∧ (∀ i, nc (Wb r) (φ i) ≠ ⊤) ∧ (∀ i, Err (la_ne mn) (SF F) φ i = 0) ∧ Sqr F ∧ Sm φ ∧
      (∀ i, Eqn 3 (φ i) (X (Sum.inl i) + X (Sum.inr i))) ∧ constantCoeff F = 1 := by
  set p := mkPar mn g0 hd
  obtain ⟨C, m, C1, it⟩ := iterate p
  obtain ⟨F, φ, A, M, tF, tφ⟩ := ap_exists (la_ne mn) (fq_eq mn g0 hd) g0 hd (la_neg mn g0 hd) (m + 3) (by omega)
  obtain ⟨K, Kt, ev⟩ := start_good p rfl rfl rfl rfl (n := m + 3) A (Cv.poly tF) (fun i => Cv.poly (tφ i))
  set k := K.toReal
  have k0 : 0 ≤ k := ENNReal.toReal_nonneg
  have eK : K = ENNReal.ofReal k := (ENNReal.ofReal_toReal Kt).symm
  have l1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ENNReal.ofReal (C * k) * ENNReal.ofReal ρ ^ 3 ≤ ENNReal.ofReal (1 / 2 ^ (m + 1)) :=
    lin_small ENNReal.ofReal_ne_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity) (by norm_num)
  have l2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ENNReal.ofReal (k + 2 * (C * k)) * ENNReal.ofReal ρ ^ 1 ≤ p.a0 := lin_small ENNReal.ofReal_ne_top p.a0_pos one_ne_zero
  obtain ⟨ρ, ⟨⟨⟨G, hE⟩, h1⟩, h2⟩, ρ0, ρ1⟩ := (((ev.and l1).and l2).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have eq : C * ρ⁻¹ ^ m * (k * ρ ^ (m + 3)) = C * k * ρ ^ 3 := by rw [pow_add, inv_pow]; field_simp
  rw [← ENNReal.ofReal_pow ρ0.le, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  rw [pow_one, ← ENNReal.ofReal_mul (by positivity)] at h2
  rw [eK, ← ENNReal.ofReal_mul k0] at G
  refine it ρ (k * ρ) (k * ρ ^ (m + 3)) F φ ρ0 ρ1.le (by positivity) (by positivity) G (fun i => (hE i).trans (le_of_eq ?_)) (fun i => (A.er i).mono (by omega)) A.nm (by rw [eq]; exact h1)
    ((ENNReal.ofReal_le_ofReal ?_).trans h2)
  · rw [eK, ← ENNReal.ofReal_pow ρ0.le, ← ENNReal.ofReal_mul k0]
  · rw [eq]
    have : ρ ^ 3 ≤ ρ := by calc ρ ^ 3 ≤ ρ ^ 1 := pow_le_pow_of_le_one ρ0.le ρ1.le (by norm_num)
      _ = ρ := pow_one _
    have ck : 0 ≤ C * k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this ck]
end Treschev.N
#print axioms Treschev.N.iterate
#print axioms Treschev.N.exists_solution
