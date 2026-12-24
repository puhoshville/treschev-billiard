import Treschev.N.MkPar
/-! # n dimensions: a polynomial approximate solution satisfies condition (H) on small balls -/
open Finset MvPowerSeries Filter Topology
open scoped ENNReal
namespace Treschev.N
theorem fam_bd {β κ : Type*} [Fintype κ] {f : κ → Ser β} (h : ∀ k, Cv (f k)) {n : ℕ} (o : ∀ k, Eqn n (f k) 0) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ k, nc (Pd ρ) (f k) ≤ K * ENNReal.ofReal ρ ^ n := by
  choose K hK hb using fun k => (h k).bd (o k)
  refine ⟨∑ k, K k, ENNReal.sum_ne_top.mpr fun k _ => hK k, (eventually_all.mpr hb).mono fun ρ h k => (h k).trans (mul_le_mul' (single_le_sum (fun _ _ => zero_le) (mem_univ k)) le_rfl)⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
theorem lamv_one {lam : ι → ℂ} (h : ∀ i, ‖lam i‖ = 1) (s) : ‖lamv lam s‖ = 1 ∧ ‖(lamv lam)⁻¹ s‖ = 1 := by
  rcases s with s | s <;> simp [lamv, h]

section
variable (p : Par ι) {φ : ι → Ser (ι ⊕ ι)} (nm : ∀ i, Eqn 3 (φ i) (X (Sum.inl i) + X (Sum.inr i)))
include nm
omit [DecidableEq ι] in
theorem nm0 (i) : constantCoeff (φ i) = 0 := by rw [(nm i).const (n := 2), map_add, constantCoeff_X, constantCoeff_X, add_zero]
theorem mz_three (l) : Eqn 3 (mz p.mz φ l) (C (p.mu l + (p.mu l)⁻¹) * model l) := by
  refine (mm_three (ym0 p.mz (nm0 nm)) (yp0 p.mz (nm0 nm)) l).trans ?_
  have a : Eqn 3 (ym p.mz φ l) (rescale (lamv p.mu)⁻¹ (X (Sum.inl l) + X (Sum.inr l))) := (nm l).rescale _
  have b : Eqn 3 (yp p.mz φ l) (rescale (lamv p.mu) (X (Sum.inl l) + X (Sum.inr l))) := (nm l).rescale _
  refine ((Eqn.refl 3 (C (1 / 2 : ℂ) : Ser (ι ⊕ ι))).mul (a.add b)).trans (Eq.subst (motive := fun z => Eqn 3 _ z) ?_ (Eqn.refl _ _))
  rw [map_add, map_add, resc_X, resc_X, resc_X, resc_X, model]
  simp only [lamv, Sum.elim_inl, Sum.elim_inr, map_add, Pi.inv_apply, inv_inv]; ring
theorem vv_three (l) : Eqn 3 (vv p.mz φ l) (C (p.mu l + (p.mu l)⁻¹) * X l) := by
  have := (mz_three p nm l).subst_right (a := fun s : ι ⊕ ι => (X (s.elim id id) : Ser ι)) fun _ => constantCoeff_X _
  refine this.trans (Eq.subst (motive := fun z => Eqn 3 _ z) ?_ (Eqn.refl _ _))
  rw [model, subst_mul hs_fd, subst_C, subst_mul hs_fd, subst_C, subst_add hs_fd, subst_X hs_fd, subst_X hs_fd]
  simp only [Sum.elim_inl, Sum.elim_inr, id]
  have : (C (1 / 2 : ℂ) : Ser ι) * 2 = 1 := by
    rw [show (2 : Ser ι) = C 2 by rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]; norm_num, ← map_mul]; norm_num
  linear_combination (C (p.mu l + (p.mu l)⁻¹) * X l) * this

variable (cφ : ∀ i, Cv (φ i))
include cφ
theorem cym (i) : Cv (ym p.mz φ i) := (cφ i).resc fun s => (lamv_one p.mn s).2
theorem cyp (i) : Cv (yp p.mz φ i) := (cφ i).resc fun s => (lamv_one p.mn s).1
theorem cmz (l) : Cv (mz p.mz φ l) := Cv.mm (cym p nm cφ) (cyp p nm cφ) (ym0 p.mz (nm0 nm)) (yp0 p.mz (nm0 nm)) l
theorem cGz : Cv (Gz p.mz φ) := Cv.GG (cym p nm cφ) (cyp p nm cφ) (ym0 p.mz (nm0 nm)) (yp0 p.mz (nm0 nm))
theorem cvv (l) : Cv (vv p.mz φ l) := (cmz p nm cφ l).fd

theorem jac_const (hV0 : p.V0 = dV p.mu) (l j) : constantCoeff (Jac (vv p.mz φ) l j) = p.V0 l j := by
  rw [Jac, (((vv_three p nm l).mono (by norm_num : 2 ≤ 3)).D j).const (n := 0), D_Cmul, D_X, hV0, dV, Matrix.diagonal_apply]
  by_cases h : l = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- the adapted coordinate of the starting point is close to the model -/
theorem start_frame [Nonempty ι] (hV0 : p.V0 = dV p.mu) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ ζ e, IsFr p.mz φ ζ e ∧ small ζ e ρ ≤ K * ENNReal.ofReal ρ := by
  have h0 := nm0 nm
  have md : ∀ l, constantCoeff (model (ι := ι) l) = 0 := model_adapted.const
  have cmd : ∀ l, Cv (model (ι := ι) l) := fun l => (Cv.C _).mul ((Cv.X _).add (Cv.X _))
  have hmd := hasSubst_of_constantCoeff_zero md
  set Δ : ι → Ser (ι ⊕ ι) := fun l => mz p.mz φ l - subst model (vv p.mz φ l)
  have cΔ : ∀ l, Cv (Δ l) := fun l => (cmz p nm cφ l).sub ((cvv p nm cφ l).subst cmd md)
  have oΔ : ∀ l, Eqn 3 (Δ l) 0 := fun l => by
    have a := (vv_three p nm l).subst_right md
    rw [subst_mul hmd, subst_C, subst_X hmd] at a
    have := (mz_three p nm l).sub a; rwa [sub_self] at this
  obtain ⟨K1, K1t, b1⟩ := fam_bd cΔ oΔ
  obtain ⟨K2, K2t, b2⟩ := ((cGz p nm cφ).sub (Cv.C 2)).bd (n := 2) (eqn_iff.mp (GG_two (ym0 p.mz h0) (yp0 p.mz h0)))
  have b3 := eventually_all.mpr fun l => (cvv p nm cφ l).small (vv0 p.mz h0 l) one_ne_zero
  have b4 := eventually_all.mpr fun l => eventually_all.mpr fun j => (((cvv p nm cφ l).D j).sub (Cv.C (p.V0 l j))).small
    (by rw [map_sub, constantCoeff_C, sub_eq_zero]; exact jac_const p nm cφ hV0 l j) p.a0_pos
  have b5 := eventually_all.mpr fun i => (cφ i).small (h0 i) p.a0_pos
  set L : ℝ := (1 - 1 / 2 : ℝ)⁻¹ ^ (2 * Fintype.card ι)
  have L1 : 1 ≤ L := one_le_pow₀ (by norm_num)
  set M1 := ENNReal.ofReal (MM p L * (2 * Fintype.card ι) ^ 2)
  set M2 := 2 * (Fintype.card ι * (ENNReal.ofReal L * p.cJ))
  have n1 := ENNReal.natCast_ne_top (Fintype.card ι)
  have M2t : M2 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top n1 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top p.cJ_fin))
  have b6 := lin_small (K := M1 * M2 * K1) (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top M2t) K1t) one_ne_zero one_ne_zero
  set B := ENNReal.ofReal L * ENNReal.ofReal (2 ^ Fintype.card ι)
  have Bt : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  set S0 := ENNReal.ofReal (sl ι (1 / 2) * 4)
  set K3 := S0 * (Fintype.card ι * (M2 * K1) + (K2 + B * K2) * B)
  have K3t : K3 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top n1 (ENNReal.mul_ne_top M2t K1t),
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨K2t, ENNReal.mul_ne_top Bt K2t⟩) Bt⟩)
  have main : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∃ ζ e, IsFr p.mz φ ζ e ∧ small ζ e (R / 2 * (1 / 2) * (1 / 2) ^ (Fintype.card ι + 3)) ≤ K3 * ENNReal.ofReal R := by
    filter_upwards [b1, b2, b3, b4, b5, b6, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with R h1 h2 h3 h4 h5 h6 hR
    obtain ⟨R0, R1⟩ := hR
    have n0 := n_pos (ι := ι)
    set t := ENNReal.ofReal R
    have t1 : t ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal R1.le
    have st : ENNReal.ofReal R⁻¹ * t = 1 := by simp only [t]; rw [← ENNReal.ofReal_mul (inv_pos.mpr R0).le, inv_mul_cancel₀ R0.ne', ENNReal.ofReal_one]
    have hq : 0 ≤ R / 2 * (1 / 2) := by positivity
    have hP := isW_ball (ι := ι) hq
    have low : ∀ x : Ser (ι ⊕ ι), nc (Wb (R / 2 * (1 / 2))) x ≤ nc (Pd R) x := fun x => (Wb_mono hq (by linarith) x).trans (nWb R0.le x)
    obtain ⟨J, hJ, _, nJ⟩ := exists_inv_mat (P := Wn R) (isW_one R0.le) (Jac (vv p.mz φ)) p.Vi
      (by rw [show (Jac (vv p.mz φ)).map constantCoeff = p.V0 from Matrix.ext fun i j => jac_const p nm cφ hV0 i j]; exact p.hV)
      (a := p.a0) (b := mx p.Vi) (fun i j => by rw [jac_const p nm cφ hV0]; exact (nWn R0.le _).trans (h4 i j)) (fun i j => le_mx _ i j) ((le_of_eq (by ring)).trans (p.use p.u3 le_rfl))
    obtain ⟨η, e0, e1, e2, e3, -⟩ := imp p hP (z := model) md (ρ := R) (δ := R / 2) (L := L) (by positivity) (by linarith) (by linarith) L1
      (fun N => by rw [sub_half]; exact lemma_two model_adapted (by positivity) (by rw [model_small]; exact zero_le) (by norm_num) (by norm_num) N)
      (vv p.mz φ) J hJ (fun l => (nWn R0.le _).trans (h3 l)) (fun i l => (Wn_mono (by linarith) (by linarith) _).trans (nJ i l)) Δ
      (fun l => by rw [((oΔ l).const (n := 2)), map_zero]) (fun l => (low _).trans (h1 l))
      (by
        have e : ENNReal.ofReal (MM p L * ((R / 2 / Fintype.card ι)⁻¹) ^ 2) = M1 * ENNReal.ofReal R⁻¹ ^ 2 := by
          have : 0 ≤ MM p L := by unfold MM; have := ENNReal.toReal_nonneg (a := p.cJ); positivity
          simp only [M1]; rw [← ENNReal.ofReal_pow (inv_pos.mpr R0).le, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
        rw [e]
        calc _ = M1 * M2 * K1 * t ^ 1 * (ENNReal.ofReal R⁻¹ * t) ^ 2 := by simp only [M2]; ring
          _ ≤ 1 := by rw [st, one_pow, mul_one]; exact h6)
    have E1 : 2 * (Fintype.card ι * (ENNReal.ofReal L * p.cJ * (K1 * t ^ 3))) = M2 * K1 * t ^ 3 := by simp only [M2]; ring
    rw [E1] at e1
    set ζ := (model : ι → Ser (ι ⊕ ι)) + η
    have z0 : ∀ i, constantCoeff (ζ i) = 0 := fun i => by simp only [ζ]; rw [Pi.add_apply, map_add, md, e0, add_zero]
    have hz := hasSubst_of_constantCoeff_zero z0
    set gi := fd (Gz p.mz φ)⁻¹
    have I : subst ζ (gam p.mz φ) * subst ζ gi = 1 := by rw [← subst_mul hz, gam_inv p h0, subst_one' hz]
    refine ⟨ζ, Gz p.mz φ * subst ζ gi, ⟨z0, fun l => by rw [e2]; simp only [Δ]; ring, by rw [mul_assoc, mul_comm (subst ζ gi), I, mul_one]⟩, ?_⟩
    have w1 : nc (Wb (R / 2 * (1 / 2))) (subst ζ gi) ≤ B := (e3 _).trans ((mul_le_mul' le_rfl ((nc_fd _ _).trans (Gzi_le p R0.le h0 le_rfl fun i => (nWb R0.le _).trans (h5 i)))).trans_eq (mul_one _))
    have w2 : nc (Wb (R / 2 * (1 / 2))) (subst ζ (gam p.mz φ - C 2)) ≤ B * (K2 * t ^ 2) :=
      (e3 _).trans (mul_le_mul' le_rfl (by rw [gam, ← fd_C, ← fd_sub]; exact (nc_fd _ _).trans ((nWb R0.le _).trans h2)))
    have w3 : nc (Wb (R / 2 * (1 / 2))) (Gz p.mz φ * subst ζ gi - 1) ≤ (K2 + B * K2) * B * t ^ 2 := by
      have : Gz p.mz φ * subst ζ gi - 1 = ((Gz p.mz φ - C 2) - subst ζ (gam p.mz φ - C 2)) * subst ζ gi := by
        rw [subst_sub hz, subst_C]
        calc _ = Gz p.mz φ * subst ζ gi - subst ζ (gam p.mz φ) * subst ζ gi := by rw [I]
          _ = _ := by ring
      rw [this]
      refine (nc_mul hP _ _).trans ((mul_le_mul' ((nc_sub _ _).trans (add_le_add ((low _).trans h2) w2)) w1).trans (le_of_eq (by ring)))
    have sp := small_pert (ζ := model) (ζ' := ζ) (e := 1) (e' := Gz p.mz φ * subst ζ gi) (ρ := R / 2 * (1 / 2)) (θ := 1 / 2) (by positivity) (by linarith) (by norm_num) (by norm_num)
    rw [model_small, zero_add] at sp
    refine sp.trans ?_
    have sl0 : 0 ≤ sl ι (1 / 2) := by unfold sl; norm_num; positivity
    have e : ENNReal.ofReal (sl ι (1 / 2) * (R / 2 * (1 / 2))⁻¹) = S0 * ENNReal.ofReal R⁻¹ := by
      simp only [S0]; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp; norm_num; ring
    rw [e]
    have s1 : ∑ l, nc (Wb (R / 2 * (1 / 2))) (ζ l - model l) ≤ Fintype.card ι * (M2 * K1) * t ^ 2 := by
      refine (sum_le_sum fun l _ => (?_ : _ ≤ M2 * K1 * t ^ 2)).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul]; ring)
      simp only [ζ]; rw [Pi.add_apply, add_sub_cancel_left]
      exact (e1 l).trans (mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' t1 (by norm_num)))
    calc _ ≤ S0 * ENNReal.ofReal R⁻¹ * (Fintype.card ι * (M2 * K1) * t ^ 2 + (K2 + B * K2) * B * t ^ 2) := mul_le_mul' le_rfl (add_le_add s1 w3)
      _ = K3 * t * (ENNReal.ofReal R⁻¹ * t) := by simp only [K3]; ring
      _ = _ := by rw [st, mul_one]
  set c : ℝ := 4 * 2 ^ (Fintype.card ι + 3)
  have c0 : 0 < c := by positivity
  have tc : Tendsto (fun ρ : ℝ => c * ρ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun ρ h => mul_pos c0 h⟩
    have : Tendsto (fun ρ : ℝ => c * ρ) (𝓝 0) (𝓝 (c * 0)) := tendsto_id.const_mul c
    rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  refine ⟨K3 * ENNReal.ofReal c, ENNReal.mul_ne_top K3t ENNReal.ofReal_ne_top, (tc.eventually main).mono fun ρ h => ?_⟩
  obtain ⟨ζ, e, h1, h2⟩ := h
  refine ⟨ζ, e, h1, ?_⟩
  have : c * ρ / 2 * (1 / 2) * (1 / 2) ^ (Fintype.card ι + 3) = ρ := by
    have : (2 : ℝ) ^ (Fintype.card ι + 3) * (1 / 2) ^ (Fintype.card ι + 3) = 1 := by rw [← mul_pow]; norm_num
    simp only [c]; linear_combination ρ * this
  rw [this, ENNReal.ofReal_mul c0.le, ← mul_assoc] at h2
  exact h2
end

/-- **Condition (H) at the start.** -/
theorem start_good [Nonempty ι] (p : Par ι) (hZ0 : p.Z0 = dZ) (hV0 : p.V0 = dV p.mu) (hH0 : p.H0 = Matrix.diagonal (fq p.mu)) (hF0 : p.F0 = 1)
    {n : ℕ} {F : Ser ι} {φ : ι → Ser (ι ⊕ ι)} (A : Ap p.lz (fq p.mu) n F φ) (cF : Cv F) (cφ : ∀ i, Cv (φ i)) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Good p ρ (K * ENNReal.ofReal ρ) F φ ∧ ∀ i, nc (Wb ρ) (Err p.lz (SF F) φ i) ≤ K * ENNReal.ofReal ρ ^ n := by
  have nm := A.nm
  have h0 := nm0 nm
  have cpl : ∀ i, Cv (pl p.lz φ i) := fun i => (cφ i).resc fun s => (lamv_one p.ln s).1
  have cmi : ∀ i, Cv (mi p.lz φ i) := fun i => (cφ i).resc fun s => (lamv_one p.ln s).2
  have w0 : ∀ s, constantCoeff (el φ (pl p.lz φ) s) = 0 := by rintro (s | s); exacts [h0 s, pl0 p.lz φ h0 s]
  have w0' : ∀ s, constantCoeff (el (mi p.lz φ) φ s) = 0 := by rintro (s | s); exacts [mi0 p.lz φ h0 s, h0 s]
  have cw : ∀ s, Cv (el φ (pl p.lz φ) s) := by rintro (s | s); exacts [cφ s, cpl s]
  have cw' : ∀ s, Cv (el (mi p.lz φ) φ s) := by rintro (s | s); exacts [cmi s, cφ s]
  have cZ : ∀ i b, constantCoeff (D b (φ i)) = p.Z0 i b := fun i b => by
    rw [(((nm i).mono (by norm_num : 2 ≤ 3)).D b).const (n := 0), map_add, D_X, D_X, hZ0, dZ]
    rcases b with b | b <;> by_cases h : b = i <;> simp [h]
  have cV := jac_const p nm cφ hV0
  have cH : ∀ i j, constantCoeff (hM p.lz (SF F) φ i j) = p.H0 i j := fun i j => by
    rw [hM, const_subst w0, ((DSF_two A.bs (Sum.inr j)).D (Sum.inl i)).const (n := 0), map_sub, D_Cmul, map_add, D_X, D_X, D_X, hH0, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have cF1 : constantCoeff F = p.F0 := by rw [A.bs.const (n := 2), hF0, map_add, map_one, map_sum]; simp
  have o1 : ∀ {β : Type _} {x : Ser β} {c : ℂ}, constantCoeff x = c → Eqn 1 (x - C c) 0 := fun {β x c} h => eqn_one (by rw [map_sub, constantCoeff_C, h, sub_self, map_zero])
  obtain ⟨K1, t1, b1⟩ := fam_bd (n := 1) cφ fun i => eqn_one (by rw [h0, map_zero])
  obtain ⟨K2, t2, b2⟩ := fam_bd (n := 1) (f := fun x : ι × (ι ⊕ ι) => D x.2 (φ x.1) - C (p.Z0 x.1 x.2)) (fun x => ((cφ _).D _).sub (Cv.C _)) fun x => o1 (cZ _ _)
  obtain ⟨K3, t3, b3⟩ := fam_bd (n := 1) (f := fun x : ι × ι => Jac (vv p.mz φ) x.1 x.2 - C (p.V0 x.1 x.2)) (fun x => ((cvv p nm cφ _).D _).sub (Cv.C _)) fun x => o1 (cV _ _)
  obtain ⟨K4, t4, b4⟩ := fam_bd (n := 1) (f := fun x : ι × ι => hM p.lz (SF F) φ x.1 x.2 - C (p.H0 x.1 x.2)) (fun x => (((cF.SF.D _).D _).subst cw w0).sub (Cv.C _)) fun x => o1 (cH _ _)
  obtain ⟨K5, t5, b5⟩ := ((cF.subst (cvv p nm cφ) (vv0 p.mz h0)).sub (Cv.C p.F0)).bd (n := 1) (o1 (by rw [const_subst (vv0 p.mz h0), cF1]))
  obtain ⟨K6, t6, b6⟩ := fam_bd (n := n) (f := fun i => Err p.lz (SF F) φ i) (fun i => ((cF.SF.D _).subst cw' w0').add ((cF.SF.D _).subst cw w0)) A.er
  obtain ⟨K7, t7, b7⟩ := start_frame p nm cφ hV0
  set K := K1 + K2 + K3 + K4 + K5 + K6 + K7
  have l7 : K7 ≤ K := le_add_self
  have l6 : K6 ≤ K := le_add_right le_add_self
  have l5 : K5 ≤ K := le_add_right (le_add_right le_add_self)
  have l4 : K4 ≤ K := le_add_right (le_add_right (le_add_right le_add_self))
  have l3 : K3 ≤ K := le_add_right (le_add_right (le_add_right (le_add_right le_add_self)))
  have l2 : K2 ≤ K := le_add_right (le_add_right (le_add_right (le_add_right (le_add_right le_add_self))))
  have l1 : K1 ≤ K := le_add_right (le_add_right (le_add_right (le_add_right (le_add_right le_self_add))))
  refine ⟨K, by simp only [K, ne_eq, ENNReal.add_eq_top, not_or]; tauto, ?_⟩
  filter_upwards [b1, b2, b3, b4, b5, b6, b7, self_mem_nhdsWithin] with ρ h1 h2 h3 h4 h5 h6 h7 hρ
  have r0 : 0 ≤ ρ := le_of_lt hρ
  simp only [pow_one] at h1 h2 h3 h4 h5
  have up : ∀ {k : ℝ≥0∞} (x : ℝ≥0∞), k ≤ K → k * x ≤ K * x := fun x h => mul_le_mul' h le_rfl
  obtain ⟨ζ, e, h8, h9⟩ := h7
  exact ⟨⟨h0, A.sm, A.sq, cZ, cV, cH, cF1, fun i => (nWb r0 _).trans ((h1 i).trans (up _ l1)), fun i b => (nWb r0 _).trans ((h2 (i, b)).trans (up _ l2)),
    fun l j => (nWn r0 _).trans ((h3 (l, j)).trans (up _ l3)), fun i j => (nWb r0 _).trans ((h4 (i, j)).trans (up _ l4)), ⟨ζ, e, h8, h9.trans (up _ l7)⟩, (nWn r0 _).trans (h5.trans (up _ l5))⟩,
    fun i => (nWb r0 _).trans ((h6 i).trans (up _ l6))⟩
end Treschev.N
#print axioms Treschev.N.start_good
