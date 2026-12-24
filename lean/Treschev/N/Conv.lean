import Treschev.N.Formal
/-! # n dimensions: convergent series form a class closed under all operations used in the construction -/
open Finset MvPowerSeries Filter Topology
open scoped ENNReal
namespace Treschev.N
section
variable {β κ : Type*}
/-- weight of the polydisc of radius r -/
noncomputable def Pd (r : ℝ) (p : β →₀ ℕ) : ℝ≥0∞ := ENNReal.ofReal r ^ p.degree
theorem isW_Pd (r : ℝ) : IsW (Pd (β := β) r) where
  zero := by simp [Pd]
  add a b := by rw [Pd, Pd, Pd, map_add, pow_add]
  fin _ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
theorem Pd_mono {r s : ℝ} (h : r ≤ s) (F : Ser β) : nc (Pd r) F ≤ nc (Pd s) F := nc_mono (fun p => pow_le_pow_left' (ENNReal.ofReal_le_ofReal h) _) F

/-- convergence on some polydisc -/
def Cv (F : Ser β) : Prop := ∃ r : ℝ, 0 < r ∧ nc (Pd r) F ≠ ⊤
theorem Cv.ev {F : Ser β} (h : Cv F) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), nc (Pd ρ) F ≠ ⊤ := by
  obtain ⟨r, r0, hr⟩ := h
  filter_upwards [Ioo_mem_nhdsGT r0] with ρ hρ using ne_top_of_le_ne_top hr (Pd_mono hρ.2.le F)
theorem Cv.of_ev {F : Ser β} (h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), nc (Pd ρ) F ≠ ⊤) : Cv F := by
  obtain ⟨r, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists; exact ⟨r, h2, h1⟩
/-- a convergent series of order n is O(ρ^n) -/
theorem Cv.bd {F : Ser β} (h : Cv F) {n : ℕ} (o : Eqn n F 0) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), nc (Pd ρ) F ≤ K * ENNReal.ofReal ρ ^ n := by
  obtain ⟨r, r0, hr⟩ := h
  refine ⟨nc (Pd r) F * ENNReal.ofReal r⁻¹ ^ n, ENNReal.mul_ne_top hr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT r0] with ρ hρ
  rw [nc, nc, mul_assoc, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun p => ?_
  by_cases hp : p.degree < n
  · rw [o p hp, map_zero, enorm_zero, zero_mul]; exact zero_le
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (not_lt.mp hp)
  have e : ENNReal.ofReal r * ENNReal.ofReal r⁻¹ = 1 := by rw [← ENNReal.ofReal_mul r0.le, mul_inv_cancel₀ r0.ne', ENNReal.ofReal_one]
  calc Pd ρ p = ENNReal.ofReal ρ ^ k * ENNReal.ofReal ρ ^ n := by rw [Pd, hk, pow_add, mul_comm]
    _ ≤ ENNReal.ofReal r ^ k * ENNReal.ofReal ρ ^ n := mul_le_mul' (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hρ.2.le) _) le_rfl
    _ = ENNReal.ofReal r ^ k * (ENNReal.ofReal r * ENNReal.ofReal r⁻¹) ^ n * ENNReal.ofReal ρ ^ n := by rw [e, one_pow, mul_one]
    _ = _ := by rw [Pd, hk, pow_add, mul_pow]; ring
theorem lin_small {K c : ℝ≥0∞} (hK : K ≠ ⊤) (hc : c ≠ 0) {n : ℕ} (hn : n ≠ 0) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), K * ENNReal.ofReal ρ ^ n ≤ c := by
  have : Tendsto (fun ρ : ℝ => K * ENNReal.ofReal ρ ^ n) (𝓝 0) (𝓝 (K * 0)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr hK)
    have := (ENNReal.continuous_pow n).tendsto 0 |>.comp (ENNReal.tendsto_ofReal (tendsto_id (α := ℝ) (x := 𝓝 0)) |>.trans (by rw [ENNReal.ofReal_zero]))
    simpa [hn, Function.comp_def] using this
  rw [mul_zero] at this
  exact ((this.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds (pos_iff_ne_zero.mpr hc)))
theorem Cv.small {F : Ser β} (h : Cv F) (o : constantCoeff F = 0) {c : ℝ≥0∞} (hc : c ≠ 0) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), nc (Pd ρ) F ≤ c := by
  obtain ⟨K, hK, b⟩ := h.bd (n := 1) (eqn_one (by rw [o, map_zero]))
  filter_upwards [b, lin_small hK hc one_ne_zero] with ρ h1 h2 using h1.trans h2

theorem Cv.C (c : ℂ) : Cv (C c : Ser β) := ⟨1, one_pos, by rw [nc_C (isW_Pd 1)]; exact enorm_ne_top⟩
theorem Cv.one : Cv (1 : Ser β) := by have := Cv.C (β := β) 1; rwa [map_one] at this
theorem nc_X (r : ℝ) (i : β) : nc (Pd r) (X i : Ser β) = ENNReal.ofReal r := by rw [X, nc_monomial]; simp [Pd]
theorem Cv.X (i : β) : Cv (X i : Ser β) := ⟨1, one_pos, by rw [nc_X]; exact ENNReal.ofReal_ne_top⟩
theorem Cv.add {F G : Ser β} (h : Cv F) (h' : Cv G) : Cv (F + G) := Cv.of_ev (by
  filter_upwards [h.ev, h'.ev] with ρ a b using ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨a, b⟩) (nc_add _ _))
theorem Cv.sub {F G : Ser β} (h : Cv F) (h' : Cv G) : Cv (F - G) := Cv.of_ev (by
  filter_upwards [h.ev, h'.ev] with ρ a b using ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨a, b⟩) (nc_sub _ _))
theorem Cv.mul {F G : Ser β} (h : Cv F) (h' : Cv G) : Cv (F * G) := Cv.of_ev (by
  filter_upwards [h.ev, h'.ev] with ρ a b using ne_top_of_le_ne_top (ENNReal.mul_ne_top a b) (nc_mul (isW_Pd _) _ _))
theorem Cv.resc {F : Ser β} (h : Cv F) {a : β → ℂ} (ha : ∀ i, ‖a i‖ = 1) : Cv (rescale a F) := by
  obtain ⟨r, r0, hr⟩ := h
  refine ⟨r, r0, ne_top_of_le_ne_top hr (nc_le fun p => ?_)⟩
  rw [coeff_rescale, enorm_mul]
  have : ‖p.prod fun s m => a s ^ m‖ = 1 := by
    rw [Finsupp.prod, norm_prod]; exact prod_eq_one fun s _ => by rw [norm_pow, ha, one_pow]
  rw [← ofReal_norm, this, ENNReal.ofReal_one, one_mul]
theorem Cv.poly [Finite β] {F : Ser β} {m : ℕ} (h : tr' m F = F) : Cv F := by
  classical
  refine ⟨1, one_pos, ?_⟩
  have fin : {p : β →₀ ℕ | p.degree < m}.Finite := by
    haveI := Fintype.ofFinite β
    refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ : β => m)).subset fun p hp i => ?_
    have : p i ≤ p.degree := by rw [Finsupp.degree_eq_sum]; exact single_le_sum (f := fun i => p i) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact this.trans (le_of_lt hp)
  rw [nc, tsum_eq_sum (s := fin.toFinset)]
  · exact ENNReal.sum_ne_top.mpr fun p _ => ENNReal.mul_ne_top enorm_ne_top ((isW_Pd 1).fin p)
  · intro p hp
    have : ¬p.degree < m := by simpa using hp
    rw [← h, coeff_tr', ite_eq_right this, enorm_zero, zero_mul]
theorem Cv.inv {F : Ser β} (h : Cv F) (h0 : constantCoeff F ≠ 0) : Cv F⁻¹ := by
  have a := (h.sub (Cv.C (constantCoeff F))).small (by rw [map_sub, constantCoeff_C, sub_self]) (c := ‖constantCoeff F‖ₑ / 2) (by simpa using h0)
  refine Cv.of_ev (a.mono fun ρ hρ => ?_)
  obtain ⟨H, h1, h2⟩ := exists_inv (isW_Pd ρ) F _ h0 hρ
  have : F⁻¹ = H := by rw [MvPowerSeries.inv_eq_iff_mul_eq_one h0, mul_comm, h1]
  rw [this]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.inv_ne_top.mpr (by simpa using h0))) h2
theorem Cv.D {F : Ser β} (h : Cv F) (i : β) : Cv (D i F) := by
  classical
  obtain ⟨r, r0, hr⟩ := h
  have e : ENNReal.ofReal r⁻¹ * ENNReal.ofReal r = 1 := by rw [← ENNReal.ofReal_mul (inv_pos.mpr r0).le, inv_mul_cancel₀ r0.ne', ENNReal.ofReal_one]
  refine ⟨r / 2, by positivity, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr) (b := ENNReal.ofReal r⁻¹ * nc (Pd r) F) ?_⟩
  have inj : Function.Injective fun p : β →₀ ℕ => p + Finsupp.single i 1 := fun a b h => add_right_cancel h
  refine le_trans ?_ (mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective inj fun p => ‖coeff p F‖ₑ * Pd r p))
  rw [nc, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [coeff_D, enorm_mul]
  have d : (p + Finsupp.single i 1).degree = p.degree + 1 := by rw [map_add]; simp
  have k : ‖((p i : ℂ) + 1)‖ₑ * Pd (r / 2) p ≤ ENNReal.ofReal r ^ p.degree := by
    have a : ‖((p i : ℂ) + 1)‖ₑ = ENNReal.ofReal ((p i : ℝ) + 1) := by
      rw [← ofReal_norm]; congr 1
      rw [show ((p i : ℂ) + 1) = (((p i + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; push_cast; ring
    rw [a, Pd, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow r0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have b : p i ≤ p.degree := by
      by_cases hi : i ∈ p.support
      · exact single_le_sum (f := fun i => p i) (fun _ _ => Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
    have c : (p i : ℝ) + 1 ≤ 2 ^ p.degree := by exact_mod_cast (Nat.succ_le_succ b).trans p.degree.lt_two_pow_self
    calc _ ≤ 2 ^ p.degree * (r / 2) ^ p.degree := by gcongr
      _ = r ^ p.degree := by rw [← mul_pow]; congr 1; ring
  calc _ = ‖coeff (p + Finsupp.single i 1) F‖ₑ * (‖((p i : ℂ) + 1)‖ₑ * Pd (r / 2) p) := mul_assoc _ _ _
    _ ≤ ‖coeff (p + Finsupp.single i 1) F‖ₑ * ENNReal.ofReal r ^ p.degree := mul_le_mul' le_rfl k
    _ = ‖coeff (p + Finsupp.single i 1) F‖ₑ * ENNReal.ofReal r ^ p.degree * (ENNReal.ofReal r⁻¹ * ENNReal.ofReal r) := by rw [e, mul_one]
    _ = _ := by simp only [Pd]; rw [d, pow_succ]; ring
theorem Cv.subst [Fintype κ] {F : Ser κ} (h : Cv F) {a : κ → Ser β} (ha : ∀ i, Cv (a i)) (a0 : ∀ i, constantCoeff (a i) = 0) : Cv (subst a F) := by
  obtain ⟨s, s0, hs⟩ := h
  have hz := hasSubst_of_constantCoeff_zero a0
  have := eventually_all.mpr fun i => (ha i).small (a0 i) (c := ENNReal.ofReal s) (by simpa using s0)
  refine Cv.of_ev (this.mono fun ρ hρ => ?_)
  have := (Loc.sb hz).norm (P := Pd ρ) (Q := Pd s) (B := 1) (fun N => ?_) F
  · rw [sb_apply, one_mul] at this; exact ne_top_of_le_ne_top hs this
  rw [sb_mono, one_mul]
  refine (nc_prod (isW_Pd ρ) _ _).trans ((prod_le_prod' fun i _ => (nc_pow (isW_Pd ρ) _ _).trans (pow_le_pow_left' (hρ i) _)).trans_eq ?_)
  rw [prod_pow_eq_pow_sum, Pd, Finsupp.degree_eq_sum]
end

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem w_le_one (t : ι →₀ ℕ) : w t ≤ 1 := by
  refine Finset.prod_le_one₀ (fun i _ => pow_nonneg (dir_nonneg t i) _) fun i _ => pow_le_one₀ (dir_nonneg t i) ?_
  exact (single_le_sum (f := fun i => dir t i) (fun j _ => dir_nonneg t j) (mem_univ i)).trans (dir_sum t)
omit [DecidableEq ι] in
theorem deg_eq (N : ι →₀ ℕ) : deg N = N.degree := by rw [Finsupp.degree_eq_sum]; rfl
theorem Wn_Pd {ρ : ℝ} (h : 0 ≤ ρ) (N : ι →₀ ℕ) : Wn ρ N ≤ Pd ρ N := by
  rw [Wn, Pd, W, deg_eq, ← ENNReal.ofReal_pow h]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (pow_nonneg h _) (Real.sqrt_le_one.mpr (w_le_one N)))
theorem nWn {ρ : ℝ} (h : 0 ≤ ρ) (F : Ser ι) : nc (Wn ρ) F ≤ nc (Pd ρ) F := nc_mono (Wn_Pd h) F
theorem nWb {ρ : ℝ} (h : 0 ≤ ρ) (F : Ser (ι ⊕ ι)) : nc (Wb ρ) F ≤ nc (Pd ρ) F := nc_mono (fun x => by
  refine (Wn_Pd h _).trans (le_of_eq ?_)
  rw [Pd, Pd, map_add]; congr 1
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sum_type]; rfl) F

theorem cv_gs : Cv (gs : Ser ι) := by
  have : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Fintype.card ι * ENNReal.ofReal ρ ^ 2 ≤ 1 := lin_small (ENNReal.natCast_ne_top _) one_ne_zero two_ne_zero
  refine Cv.of_ev (this.mono fun ρ hρ => ?_)
  have := gs_bound (isW_Pd ρ) (a := (X : ι → Ser ι)) (fun i => constantCoeff_X i) (fun i => (nc_X ρ i).le) hρ
  rw [subst_self] at this
  have e : (gs : Ser ι) = (gs - 1) + 1 := by ring
  rw [e]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.one_ne_top (this.trans hρ), by rw [nc_one (isW_Pd ρ)]; exact ENNReal.one_ne_top⟩) (nc_add _ _)
section
variable {β : Type*} {y y' : ι → Ser β} (h : ∀ i, Cv (y i)) (h' : ∀ i, Cv (y' i)) (z : ∀ i, constantCoeff (y i) = 0) (z' : ∀ i, constantCoeff (y' i) = 0)
include h h' z z'
theorem Cv.GG : Cv (GG y y') := (cv_gs.subst h z).add (cv_gs.subst h' z')
theorem Cv.mm (l) : Cv (mm y y' l) := ((h l).add (h' l)).mul ((Cv.GG h h' z z').inv (by rw [GG_zero z z']; norm_num))
end
theorem Cv.SF {F : Ser ι} (h : Cv F) : Cv (SF F) :=
  (Cv.GG (fun _ => Cv.X _) (fun _ => Cv.X _) (X0 _) (X0 _)).mul (h.subst (Cv.mm (fun _ => Cv.X _) (fun _ => Cv.X _) (X0 _) (X0 _)) (mm_zero (X0 _) (X0 _)))
theorem Cv.fd {F : Ser (ι ⊕ ι)} (h : Cv F) : Cv (fd F) := h.subst (fun _ => Cv.X _) fun _ => constantCoeff_X _
end Treschev.N
#print axioms Treschev.N.Cv.SF
#print axioms Treschev.N.Cv.D
