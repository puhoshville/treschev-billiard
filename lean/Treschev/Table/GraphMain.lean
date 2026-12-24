import Treschev.Table.GraphNormal
set_option linter.deprecated false

/-! # Theorem 1.2 in Treschev's coordinates (Section 1.3)

`treschev_graph` is the planar case of the part of Conjecture 1 in D. Treschev, *A locally integrable multi-dimensional billiard system*,
that concerns the table. To read the statement one needs `GraphSol` with `chordSq`, `force` (GraphEq.lean), `IsGraph` with `px`, `py`
(Graph.lean), `Formal` (Final.lean) and the operations on series used there. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

/-- The Diophantine condition for λ and for -λ. -/
theorem Dio.neg {lam : ℂ} (hl : ‖lam‖ = 1) {γ τ : ℝ} (h : Dio lam γ τ) : Dio (-lam) (γ * 2 ^ (-τ) / 2) τ := fun s hs => by
  have b := h (s + s) (by omega)
  have l0 : lam ≠ 0 := norm_ne_zero_iff.mp (by rw [hl]; exact one_ne_zero)
  have e : lam ^ (s + s) = ((-lam) ^ s) ^ 2 := by rw [zpow_add₀ l0, ← mul_zpow, ← neg_mul_neg, mul_zpow, sq]
  have a : |((s + s : ℤ) : ℝ)| = 2 * |(s : ℝ)| := by push_cast; rw [← two_mul, abs_mul, abs_two]
  rw [e, a, Real.mul_rpow two_pos.le (abs_nonneg _)] at b
  set x := (-lam) ^ s
  have nx : ‖x‖ = 1 := by simp only [x]; rw [norm_zpow, norm_neg, hl, one_zpow]
  have c : ‖x ^ 2 - 1‖ ≤ 2 * ‖x - 1‖ := by
    rw [show x ^ 2 - 1 = (x + 1) * (x - 1) by ring, norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by rw [nx, norm_one]; norm_num)) (norm_nonneg _)
  linarith [b, c]

/-- the real structure: exchange z and w and conjugate the coefficients -/
noncomputable def rl (F : DS) : DS := sw (cj F)
theorem rl_iff {F : DS} : rl F = F ↔ ∀ p : ℕ × ℕ, cf F p.swap = starRingEnd ℂ (cf F p) := by
  constructor
  · intro h p
    have := congrArg (fun G => cf G p.swap) h
    simp only [rl, cf_sw, cf_cj, Prod.swap_swap] at this; exact this.symm
  · intro h; refine ext_cf fun p => ?_
    rw [rl, cf_sw, cf_cj, h, Complex.conj_conj]
theorem rl_comp {c : PowerSeries ℂ} (hc : cj1 c = c) {G : DS} (o : Ord 1 G) (h : rl G = G) : rl (comp c G) = comp c G := by
  rw [rl, cj_comp _ o, hc, hom_comp hom_sw (cj_ord o), ← rl, h]
theorem rl_nrm {lam : ℂ} (hc : starRingEnd ℂ lam = lam⁻¹) {φ : DS} (h : rl φ = φ) : rl (nrmA lam φ) = nrmA lam φ := by
  have k : starRingEnd ℂ (1 / 2) = 1 / 2 := by simp [cj_two]
  rw [rl, nrmA, map_mul, map_add, cj_K, k, cj_rot, map_inv₀, hc, inv_inv, sw_K, sw_add, sw_rot, ← rl, h]

theorem cj_px {g : PowerSeries ℂ} (hg : cj1 g = g) : cj1 (px g) = px g := by
  rw [px, map_add, map_mul, map_mul, cj_dd, hg, cj_sin, cj_cos]

/-- the graph of a real support function is real -/
theorem graph_real {g F : PowerSeries ℂ} (r : Reg g) (hF : IsGraph g F) (hg : cj1 g = g) : cj1 F = F := by
  refine graph_unique r hF ?_
  have p0 := px0 r.even
  have x : cj1 (px g) = px g := cj_px hg
  have y : cj1 (py g) = py g := by rw [py, map_sub, map_mul, map_mul, cj_dd, hg, cj_sin, cj_cos]
  have e : ∀ a : PowerSeries ℂ, cj (emb a) = emb (cj1 a) := fun a => ext_cf fun p => by
    rw [cf_cj, cf_emb, cf_emb]; split_ifs
    · rw [coeff_cj1]
    · simp
  have inj : ∀ {a b : PowerSeries ℂ}, emb a = emb b → a = b := fun {a b} h => by
    ext i; have := congrArg (fun G => cf G (i, 0)) h; simpa [cf_emb] using this
  refine inj ?_
  rw [IsGraph] at hF
  rw [← comp_emb _ _ p0]
  have := congrArg (fun a => cj (emb a)) hF
  simp only [← comp_emb F _ p0] at this
  rw [cj_comp _ (emb_ord p0), e, x] at this
  rw [this, e, map_neg, y]

theorem cv_px {g : PowerSeries ℂ} (cg : Cv (emb g)) : Cv (emb (px g)) := by
  rw [px, map_add, map_mul, map_mul]; exact (cg.mul cv_sin).add ((cv_dd cg).mul cv_cos)

set_option maxHeartbeats 800000 in
/-- For every a there is a real convergent solution with the linear part a(z+w). -/
theorem exists_chi {lam : ℂ} (nl : ‖lam‖ = 1) (hc : starRingEnd ℂ lam = lam⁻¹) (h2 : 1 + lam ≠ 0) (h3 : 1 + lam⁻¹ ≠ 0) {f : PowerSeries ℂ} {φ : DS}
    (S : Formal lam f φ) (sy : sw φ = φ) (re : cj φ = φ) (od : OddS φ) (cφ : Cv φ) {g F : PowerSeries ℂ} {f₀ : ℝ} (rg : Reg g) (hF : IsGraph g F)
    (eF : ∀ i, Odd i → coeff i F = 0) (F0' : coeff 0 F = f₀) (g0 : coeff 0 g = ((-f₀ : ℝ) : ℂ)) (gr : cj1 g = g) (cg : Cv (emb g))
    (E₀ : EL lam g φ = 0) {k : ℝ} (k0 : (k : ℂ) ≠ 0) (p1 : coeff 1 (px g) = (k : ℂ)) (a : ℝ) :
    ∃ χ : DS, GraphSol (-lam) f₀ a a F χ ∧ (∀ p : ℕ × ℕ, cf χ p.swap = starRingEnd ℂ (cf χ p)) ∧
        ∃ r : ℝ, 0 < r ∧ Summable fun p : ℕ × ℕ => ‖cf χ p‖ * r ^ (p.1 + p.2) := by
  have hl : lam ≠ 0 := norm_ne_zero_iff.mp (by rw [nl]; exact one_ne_zero)
  set t : ℂ := 2 * a / (k * (1 + lam⁻¹)) with ht
  set t' : ℂ := 2 * a / (k * (1 + lam)) with ht'
  have ct : starRingEnd ℂ t = t' := by
    rw [ht, ht', map_div₀, map_mul, map_mul, map_add, map_inv₀, hc, inv_inv, Complex.conj_ofReal, Complex.conj_ofReal, map_one, cj_two]
  have ct' : starRingEnd ℂ t' = t := by rw [← ct, Complex.conj_conj]
  have H := hom_scl t t'
  set ω := scl t t' φ with hω
  have o := ord_one S.z0
  have oω : Ord 1 ω := H.ord 1 _ o
  have odω : OddS ω := fun p hp => by rw [hω, cf_scl, od p hp, mul_zero]
  have Eω : EL lam g ω = 0 := by
    rw [hω, ← EL_hom H hl g o (fun F => scl_rot _ _ _ F) (fun F => scl_rot _ _ _ F), E₀]
    have := H.sub 0 0; rwa [sub_self, sub_self] at this
  have rω : rl ω = ω := rl_iff.mpr fun p => by
    have a1 : cf φ p.swap = cf φ p := by have := congrArg (fun G => cf G p) sy; simpa only [cf_sw] using this
    have a2 : starRingEnd ℂ (cf φ p) = cf φ p := by have := congrArg (fun G => cf G p) re; simpa only [cf_cj] using this
    rw [hω, cf_scl, cf_scl, a1, map_mul, map_mul, map_pow, map_pow, ct, ct', a2, Prod.fst_swap, Prod.snd_swap]; ring
  have cω : Cv ω := cφ.scl t t'
  obtain ⟨oχ, l, L2, L0, E⟩ := to_graph hl rg hF oω odω Eω (f₀ := f₀) g0
  have on := nrm_ord (lam := lam) oω
  refine ⟨comp (px g) (nrmA lam ω), ⟨eF, F0', oχ, ?_, ?_, l, L2, L0, E⟩, rl_iff.mp (rl_comp (cj_px gr) on (rl_nrm hc rω)), summable_of_nm ?_⟩
  · have z : cf ω (1, 0) = t := by rw [hω, cf_scl, S.z1]; simp
    have e : t * (k * (1 + lam⁻¹)) = 2 * a := div_mul_cancel₀ _ (mul_ne_zero k0 h3)
    rw [cf1_comp _ on (p := (1, 0)) rfl, p1, nrmA, cf_K_mul, cf_add, cf_rot, z]
    simp only [Nat.cast_one, Nat.cast_zero, sub_zero, zpow_one]; linear_combination e / 2
  · rw [cf1_comp _ on (p := (0, 1)) rfl, p1, nrmA, cf_K_mul, cf_add, cf_rot, hω, cf_scl, S.z2, ht']
    norm_num; field_simp; ring
  · have cn : Cv (nrmA lam ω) := (cv_K _).mul ((cω.rot (by rw [norm_inv, nl, inv_one])).add cω)
    exact Cv.comp (cv_px cg) cn on

set_option maxHeartbeats 1000000 in
/-- **Theorem 1.2 in Treschev's coordinates.** Let λ_* = e^{iθ} be Diophantine and f₀ < 0. There is a real convergent series F such that
the billiard between the graphs of F and -F is conjugate to the rotation by λ_*: for every a > 0 there is a convergent conjugacy
χ = a(z+w) + ⋯, real when w = z̄. Every formal solution with χ odd, χ = az + bw + ⋯,
ab ≠ 0, has this F; neither convergence nor reality is assumed. Finally, F is the graph of the boundary whose
support function is -f₀ f, where f is the series of Theorem 1.2 for λ = -λ_*. -/
theorem treschev_graph (θ γ τ f₀ : ℝ) (hγ : 0 < γ)
    (hd : ∀ s : ℤ, s ≠ 0 → γ * |(s : ℝ)| ^ (-τ) ≤ ‖Complex.exp (θ * Complex.I) ^ s - 1‖) (hf : f₀ < 0) :
    ∃ F : PowerSeries ℂ,
      (∀ i, (coeff i F).im = 0) ∧
      (∃ r : ℝ, 0 < r ∧ Summable fun i => ‖coeff i F‖ * r ^ i) ∧
      (∀ a : ℝ, 0 < a → ∃ χ : DS, GraphSol (Complex.exp (θ * Complex.I)) f₀ a a F χ ∧
        (∀ p : ℕ × ℕ, cf χ p.swap = starRingEnd ℂ (cf χ p)) ∧
        ∃ r : ℝ, 0 < r ∧ Summable fun p : ℕ × ℕ => ‖cf χ p‖ * r ^ (p.1 + p.2)) ∧
      (∀ (a b : ℂ) (F' : PowerSeries ℂ) (χ' : DS), a ≠ 0 → b ≠ 0 → GraphSol (Complex.exp (θ * Complex.I)) f₀ a b F' χ' → F' = F) ∧
      ∃ (f : PowerSeries ℂ) (φ : DS), Formal (-Complex.exp (θ * Complex.I)) f φ ∧ IsGraph (PowerSeries.C ((-f₀ : ℝ) : ℂ) * f) F := by
  set θ' : ℝ := θ + Real.pi with hθ'
  have el : Complex.exp (θ' * Complex.I) = -Complex.exp (θ * Complex.I) := by
    rw [hθ']; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have es : Complex.exp (θ * Complex.I) = -Complex.exp (θ' * Complex.I) := by rw [el, neg_neg]
  have hγ' : 0 < γ * 2 ^ (-τ) / 2 := by have := Real.rpow_pos_of_pos two_pos (-τ); positivity
  have hd' : Dio (Complex.exp (θ' * Complex.I)) (γ * 2 ^ (-τ) / 2) τ := by
    rw [el]; exact Dio.neg (Complex.norm_exp_ofReal_mul_I θ) hd
  rw [es, neg_neg]
  set lam := Complex.exp (θ' * Complex.I) with hlam
  have hl : lam ≠ 0 := Complex.exp_ne_zero _
  have hc : starRingEnd ℂ lam = lam⁻¹ := (Complex.inv_eq_conj (Complex.norm_exp_ofReal_mul_I θ')).symm
  have nl : ‖lam‖ = 1 := Complex.norm_exp_ofReal_mul_I θ'
  have h1 : lam ≠ -1 := fun h => dio_ne hγ' hd' 2 (by norm_num) (by rw [h]; norm_num)
  have h3 : 1 + lam⁻¹ ≠ 0 := fun h => h1 (by field_simp at h; linear_combination h)
  have h2 : 1 + lam ≠ 0 := fun h => h1 (by linear_combination h)
  obtain ⟨f, rf, ⟨ρ, ρ0, sf⟩, ⟨φ₀, S₀, y₀, o₀, ρ', ρ0', s₀⟩, un⟩ := treschev θ' _ τ hγ' hd'
  have cf' : Cv (emb f) := ⟨ρ, ρ0, by rw [← n1_emb]; exact n1_of_summable ρ0.le sf⟩
  obtain ⟨φ, S, sy, re, od, cφ⟩ := real_conj hγ' hd' rf S₀ y₀ o₀ ⟨ρ', ρ0', nm_of_summable ρ0'.le s₀⟩
  -- the support function
  set c : ℂ := ((-f₀ : ℝ) : ℂ) with hcc
  have c0 : c ≠ 0 := by rw [hcc]; exact_mod_cast (neg_pos.mpr hf).ne'
  set g := PowerSeries.C c * f with hg
  have cos0' : Real.cos (θ' / 2) ≠ 0 := fun h => h1 (by
    have : lam = Complex.exp ((θ' / 2 : ℝ) * Complex.I) ^ 2 := by rw [← Complex.exp_nat_mul, hlam]; congr 1; push_cast; ring
    have k : ((Real.sin (θ' / 2) : ℝ) : ℂ) ^ 2 = 1 := by have := Real.sin_sq_add_cos_sq (θ' / 2); rw [h] at this; exact_mod_cast (by linarith : Real.sin (θ' / 2) ^ 2 = 1)
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h, Complex.ofReal_zero, zero_add, mul_pow, k, Complex.I_sq, one_mul])
  have f2 := (f_coeff cos0' S od).1
  have g0 : coeff 0 g = c := by rw [hg, coeff_C_mul, S.f0, mul_one]
  have p1 : coeff 1 (px g) = ((-f₀ * (1 + Real.tan (θ' / 2) ^ 2) : ℝ) : ℂ) := by
    rw [px1, hg, coeff_C_mul, coeff_C_mul, S.f0, f2, hcc]; push_cast; ring
  have pos : 0 < -f₀ * (1 + Real.tan (θ' / 2) ^ 2) := mul_pos (neg_pos.mpr hf) (by positivity)
  have rg : Reg g := ⟨fun i hi => by rw [hg, coeff_C_mul, S.even i hi, mul_zero], by rw [← px1, p1]; exact_mod_cast pos.ne'⟩
  have cg : Cv (emb g) := by
    have : emb g = K c * emb f := by rw [hg, map_mul]; congr 1; exact emb_C _
    rw [this]; exact (cv_K c).mul cf'
  have gr : cj1 g = g := by
    ext i; rw [coeff_cj1, hg, coeff_C_mul, map_mul, Complex.conj_eq_iff_im.mpr (rf i), hcc, Complex.conj_ofReal]
  obtain ⟨F, hF, eF, F0, cF⟩ := graph_of_support rg
  have F0' : coeff 0 F = f₀ := by rw [F0, g0, hcc]; push_cast; ring
  refine ⟨F, fun i => ?_, summable_of_n1 (cF cg), fun a _ => ?_, fun a b F' χ' ha hb s => ?_, f, φ, S, hF⟩
  · have := congrArg (coeff i) (graph_real rg hF gr)
    rw [coeff_cj1] at this; exact Complex.conj_eq_iff_im.mp this
  · exact exists_chi nl hc h2 h3 S sy re od cφ rg hF eF F0' g0 gr cg (by rw [hg, EL_smul _ _ _ (ord_one S.z0), S.eq, mul_zero]) (by exact_mod_cast pos.ne') p1 a
  · obtain ⟨g', φ', rg', hg', g0', oφ', n1, n2, E', -⟩ := of_graph hl h1 hf.ne ha hb s
    have H := hom_scl (cf φ' (1, 0))⁻¹ (cf φ' (0, 1))⁻¹
    have F1 : Formal lam (PowerSeries.C c⁻¹ * g') (scl (cf φ' (1, 0))⁻¹ (cf φ' (0, 1))⁻¹ φ') := by
      refine ⟨fun i hi => by rw [coeff_C_mul, rg'.even i hi, mul_zero], by rw [coeff_C_mul, g0']; exact inv_mul_cancel₀ c0, ?_, ?_, ?_, ?_⟩
      · rw [cf_scl, ord1_iff.mp oφ', mul_zero]
      · rw [cf_scl]; simp [n1]
      · rw [cf_scl]; simp [n2]
      · rw [EL_smul _ _ _ (H.ord 1 _ oφ'), ← EL_hom H hl g' oφ' (fun F => scl_rot _ _ _ F) (fun F => scl_rot _ _ _ F), E']
        have := H.sub 0 0; rw [sub_self, sub_self] at this; rw [this, mul_zero]
    have e : g' = g := by
      rw [hg, ← un _ _ F1, ← mul_assoc, ← map_mul, mul_inv_cancel₀ c0, map_one, one_mul]
    rw [e] at hg'
    exact graph_unique rg hF hg'
end Treschev
