import Treschev.N.StepT
/-! # n dimensions: the implicit function in the form used for the stability of v and ζ -/
open Finset MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- the constant in the smallness condition -/
noncomputable def MM (p : Par ι) (L : ℝ) : ℝ := 8 * Fintype.card ι * (p.cJ.toReal + 1) * L ^ 2 * 2 ^ Fintype.card ι

theorem imp [Nonempty ι] (p : Par ι) {P : (β →₀ ℕ) → ℝ≥0∞} (hP : IsW P) {z : ι → Ser β} (z0 : ∀ i, constantCoeff (z i) = 0) {ρ δ L : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1) (dr : δ < ρ) (L1 : 1 ≤ L)
    (hZ : ∀ K : ι →₀ ℕ, nc P (∏ i, z i ^ K i) ≤ ENNReal.ofReal L * Wn (ρ - δ) K) (v : ι → Ser ι) (J : Matrix ι ι (Ser ι)) (hJ : Jac v * J = 1)
    (hV : ∀ l, nc (Wn ρ) (v l) ≤ 1) (hc : ∀ i l, nc (Wn (ρ - δ)) (J i l) ≤ p.cJ) (Δ : ι → Ser β) (Δ0 : ∀ i, constantCoeff (Δ i) = 0) {A : ℝ≥0∞} (hΔ : ∀ i, nc P (Δ i) ≤ A)
    (hs : ENNReal.ofReal (MM p L * ((δ / Fintype.card ι)⁻¹) ^ 2) * (2 * (Fintype.card ι * (ENNReal.ofReal L * p.cJ * A))) ≤ 1) :
    ∃ η : ι → Ser β, (∀ i, constantCoeff (η i) = 0) ∧ (∀ i, nc P (η i) ≤ 2 * (Fintype.card ι * (ENNReal.ofReal L * p.cJ * A))) ∧
      (∀ l, subst (z + η) (v l) = subst z (v l) + Δ l) ∧
      (∀ Q : Ser ι, nc P (subst (z + η) Q) ≤ ENNReal.ofReal L * ENNReal.ofReal (2 ^ Fintype.card ι) * nc (Wn ρ) Q) ∧
      ∀ Q : Ser ι, nc P (subst (z + η) Q - subst z Q) ≤
        ENNReal.ofReal L * (ENNReal.ofReal (2 ^ Fintype.card ι) * (2 * (ENNReal.ofReal (δ / Fintype.card ι)⁻¹ * (2 * (Fintype.card ι * (ENNReal.ofReal L * p.cJ * A)))))) * nc (Wn ρ) Q := by
  have n1 := n_pos (ι := ι)
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set t : ℝ := 2 ^ Fintype.card ι
  have t1 : 1 ≤ t := one_le_pow₀ (by norm_num)
  set c := p.cJ.toReal
  have c0 : 0 ≤ c := ENNReal.toReal_nonneg
  have cc : p.cJ = ENNReal.ofReal c := (ENNReal.ofReal_toReal p.cJ_fin).symm
  have nn : (Fintype.card ι : ℝ≥0∞) = ENNReal.ofReal n := (ENNReal.ofReal_natCast _).symm
  set M := MM p L
  have hM : M = 8 * n * (c + 1) * L ^ 2 * t := rfl
  have M8 : 8 ≤ M := by
    have L2 : 1 ≤ L ^ 2 := one_le_pow₀ L1
    calc (8 : ℝ) = 8 * 1 * 1 * 1 * 1 := by norm_num
      _ ≤ _ := by rw [hM]; gcongr; linarith
  set s := δ / n
  have s0 : 0 < s := by positivity
  have s1 : s ≤ 1 := div_le_one_of_le₀ (d1.trans n1) (by linarith)
  set E := 2 * (Fintype.card ι * (ENNReal.ofReal L * p.cJ * A))
  have K0 : 0 < M * s⁻¹ ^ 2 := by positivity
  have Et : E ≠ ⊤ := fun h => by
    rw [h, ENNReal.mul_top (by simpa using K0)] at hs; exact absurd hs (by simp)
  set x := E.toReal / s
  have E0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
  have x0 : 0 ≤ x := by positivity
  have xs : x * s = E.toReal := by simp only [x]; field_simp
  have Exs : E = ENNReal.ofReal (x * s) := by rw [xs, ENNReal.ofReal_toReal Et]
  have hx : M * x ≤ s := by
    rw [← ENNReal.ofReal_toReal Et, ← ENNReal.ofReal_mul K0.le, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hs
    calc M * x = (M * s⁻¹ ^ 2 * E.toReal) * s := by simp only [x]; field_simp
      _ ≤ 1 * s := by gcongr
      _ = s := one_mul _
  have x8 : x ≤ 1 / 8 := by nlinarith
  have ex : ENNReal.ofReal x = ENNReal.ofReal s⁻¹ * E := by
    rw [← ENNReal.ofReal_toReal Et, ← ENNReal.ofReal_mul (inv_pos.mpr s0).le]; congr 1; simp only [x]; field_simp
  have r0 : 0 ≤ ρ - δ := by linarith
  have hr : 0 < ρ := by linarith
  have hd : ρ - δ + Fintype.card ι * s ≤ ρ := by
    have : n * s = δ := by simp only [s]; field_simp
    rw [← hn, this]; linarith
  have cond : Fintype.card ι * (ENNReal.ofReal L * p.cJ * (A + ENNReal.ofReal L * ENNReal.ofReal (2 ^ Fintype.card ι * (2 * x) ^ 2) * 1)) ≤ ENNReal.ofReal (x * s) := by
    set Y := Fintype.card ι * (ENNReal.ofReal L * p.cJ * (ENNReal.ofReal L * ENNReal.ofReal (2 ^ Fintype.card ι * (2 * x) ^ 2) * 1))
    have hY : 2 * Y ≤ E := by
      rw [Exs]; simp only [Y]
      rw [nn, cc, mul_one, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ = (8 * n * c * L ^ 2 * t) * x * x := by simp only [t]; ring
        _ ≤ M * x * x := by rw [hM]; gcongr; linarith
        _ ≤ s * x := by gcongr
        _ = _ := mul_comm _ _
    rw [← Exs, mul_add, mul_add]
    change Fintype.card ι * (ENNReal.ofReal L * p.cJ * A) + Y ≤ E
    refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp ?_
    rw [mul_add, two_mul E]; exact add_le_add le_rfl hY
  obtain ⟨η, h1, h2, h3⟩ := implicit hP z0 r0 hr s0.le hd x0 (by linarith) hZ v J hJ (V := 1) hV hc Δ Δ0 hΔ cond
  have hz := hasSubst_of_constantCoeff_zero z0
  have hs' : HasSubst (z + η) := hz.add (hasSubst_of_constantCoeff_zero h1)
  refine ⟨η, h1, fun i => (h2 i).trans Exs.ge, h3, fun Q => taylor_zero hP r0 hr s0.le hd x0 (by linarith) hZ h2 hs' Q, fun Q => ?_⟩
  refine (taylor_one hP r0 hr s0.le hd x0 (by linarith) hZ h2 hz hs' Q).trans (mul_le_mul' (mul_le_mul' le_rfl (le_of_eq ?_)) le_rfl)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ex, ENNReal.ofReal_ofNat]
end Treschev.N
#print axioms Treschev.N.imp
