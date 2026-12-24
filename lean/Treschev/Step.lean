import Treschev.StepQ
import Treschev.StepT
set_option linter.deprecated false

/-! # Proposition 2, assembled: one Newton step with estimates. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

noncomputable def Wr (lam : ℂ) (h a b : DS) : DS := h * (K lam⁻¹ * (a * rot lam b) - K lam * (rot lam a * b))

/-- What is assumed about (q,φ) on the radius ρ. Here v, ζ, κ, μ are as in Lemma 1: v(ζ) = m/(2c₀), μ = e^{iθ/2}.
K0 bounds q∘v; h0, w0 are the values at 0 of ∂₁₂S and of the Wronskian. -/
structure Good (κ μ : ℂ) (v : PowerSeries ℂ) (ζ : DS) (q : PowerSeries ℂ) (φ : DS) (ρ ε K0 : ℝ) (h0 w0 : ℂ) (r : ℝ) : Prop where
  ad : Adapted ζ (CC μ φ) ρ ε
  small : 400 * ε ≤ 1
  zord : Ord 1 ζ
  vz : comp v ζ = mm κ μ φ
  v0 : coeff 0 v = 0
  v1 : coeff 1 v = 1
  vodd : ∀ i, Even i → coeff i v = 0
  dv : n1 ρ (dd v - 1) ≤ ENNReal.ofReal (1 / 2)
  ford : Ord 1 φ
  fsym : sw φ = φ
  fodd : par φ = -φ
  f1 : nm ρ φ ≤ ENNReal.ofReal 1
  fz : nm ρ (dz φ - 1) ≤ ENNReal.ofReal (1 / 2)
  qeven : EvenQ q
  K0p : 0 ≤ K0
  qK : n1 ρ (q.subst v) ≤ ENNReal.ofReal K0
  h0n : h0 ≠ 0
  w0n : w0 ≠ 0
  hc : nm r (hh κ μ q φ - K h0) ≤ ENNReal.ofReal (‖h0‖ / 4)
  wc : nm r (Wr (μ * μ) (hh κ μ q φ) (dz φ) (dw φ) - K w0) ≤ ENNReal.ofReal (‖w0‖ / 4)

variable {κ μ : ℂ} {q v : PowerSeries ℂ} {φ ζ : DS} {ρ ε K0 e γ τ δ : ℝ} {h0 w0 : ℂ}

theorem n1_add {r x y : ℝ} {a b : PowerSeries ℂ} (ha : n1 r a ≤ ENNReal.ofReal x) (hb : n1 r b ≤ ENNReal.ofReal y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : n1 r (a + b) ≤ ENNReal.ofReal (x + y) := by
  rw [n1_emb] at ha hb ⊢; rw [map_add]; exact badd ha hb hx hy

/-- Explicit form. -/
theorem step_explicit (hμ : ‖μ‖ = 1) (hγ : 0 < γ) (hτ : 0 < τ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hρ1 : ρ ≤ 1)
    (hd : Dio (μ * μ) γ τ) (G : Good κ μ v ζ q φ ρ ε K0 h0 w0 (ρ * Real.exp (-δ) * Real.exp (-δ)))
    (he : 0 ≤ e) (nE : nm ρ (EE κ μ q φ) ≤ ENNReal.ofReal e)
    {A1 R A e1 e2 U : ℝ} (hA1 : A1 = 4 / δ ^ 2 * (9 * ρ * e)) (hR : R = ρ * δ / 54) (hA : A = 4 / δ ^ 2 * (K0 + 9 * ρ * e))
    (he1 : e1 = e + 3 * (‖κ‖ * (A1 / R) + A1)) (he2 : e2 = 3 / (ρ * Real.exp (-δ) * Real.exp (-δ) * δ) * e1)
    (hU : U = 32 * Mdiv γ τ δ ^ 2 * e1 / ‖h0‖)
    (s1 : 3 * (‖κ‖ ^ 2 * (A1 / R ^ 2) + A1) ≤ ‖h0‖ / 4) (s2 : 9 / 2 * (3 * (‖κ‖ ^ 2 * (A1 / R ^ 2) + A1)) ≤ ‖w0‖ / 4)
    (s3 : (‖κ‖ + 1) * U ≤ R / 4) :
    ∃ (dq : PowerSeries ℂ) (u : DS), EvenQ dq ∧ sw u = u ∧ par u = -u ∧
      (∀ n, Ord n (EE κ μ q φ) → Ord n u ∧ ∀ i < n + 1, coeff i dq = 0) ∧
      n1 ρ (dq.subst v) ≤ ENNReal.ofReal (9 * ρ * e) ∧
      nm (ρ * Real.exp (-δ) * Real.exp (-δ) * Real.exp (-δ) * Real.exp (-δ) * Real.exp (-δ)) u ≤ ENNReal.ofReal U ∧
      nm (ρ * Real.exp (-δ) * Real.exp (-δ) * Real.exp (-δ) * Real.exp (-δ) * Real.exp (-δ)) (EE κ μ (q + dq) (φ + u)) ≤
        ENNReal.ofReal ((16 / ‖h0‖ + 2048 / ‖w0‖) * Mdiv γ τ δ ^ 2 * e1 * e2 +
          24 * (‖κ‖ * (A / R) + A) * (2 * ((‖κ‖ + 1) * U) / R) ^ 2) := by
  have ρ0 := G.ad.rho_pos
  have μ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hl : ‖μ * μ‖ = 1 := by rw [norm_mul, hμ, one_mul]
  have K00 := G.K0p
  have hp : 0 < ‖h0‖ := norm_pos_iff.mpr G.h0n
  have wp : 0 < ‖w0‖ := norm_pos_iff.mpr G.w0n
  have R0 : 0 < R := by rw [hR]; positivity
  have R1 : R ≤ 1 := by rw [hR]; nlinarith
  have A10 : 0 ≤ A1 := by rw [hA1]; positivity
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have e10 : 0 ≤ e1 := by rw [he1]; positivity
  have e20 : 0 ≤ e2 := by rw [he2]; positivity
  have U0 : 0 ≤ U := by rw [hU]; positivity
  have E1 : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have E0 := Real.exp_pos (-δ)
  set E := Real.exp (-δ) with hE
  set r2 := ρ * E * E with hr2
  have r20 : 0 < r2 := by positivity
  have le2 : r2 ≤ ρ := (mul_le_of_le_one_right (by positivity) E1).trans (mul_le_of_le_one_right ρ0.le E1)
  set r3 := r2 * E with hr3
  have r30 : 0 < r3 := by positivity
  have le3 : r3 ≤ r2 := mul_le_of_le_one_right r20.le E1
  set r5 := r3 * E * E with hr5
  have le5 : r5 ≤ r3 := (mul_le_of_le_one_right (by positivity) E1).trans (mul_le_of_le_one_right r30.le E1)
  have ε4 : ε ≤ 1 / 4 := by linarith [G.small]
  have swone : sw (1 : DS) = 1 := hom_sw.one
  have fw : sw (dz φ) = dw φ := by rw [dz_sw, sw_sw, G.fsym]
  have nz' : nm ρ (dw φ - 1) ≤ ENNReal.ofReal (1 / 2) := by
    rw [← fw, ← swone, ← hom_sw.sub, nm_sw]; exact G.fz
  have near : ∀ {r : ℝ} {F : DS}, nm r (F - 1) ≤ ENNReal.ofReal (1 / 2) → nm r F ≤ ENNReal.ofReal (3 / 2) := fun h => by
    rw [← K_one] at h
    exact (bnear h (by norm_num)).trans (ENNReal.ofReal_le_ofReal (by rw [norm_one]; norm_num))
  obtain ⟨dq, dev, davg, dn, dord⟩ := q_step (q := q) G.ad G.small μ0 G.ford G.zord G.v0 G.v1 G.vodd G.vz (near nz') he nE
  have hs : HasSubst v := HasSubst.of_constantCoeff_zero' (by simpa using G.v0)
  -- control of all derivatives
  have T1 : Tay r2 A1 R dq (mm κ μ φ) := by
    rw [← G.vz, hA1, hR]; exact tay_of_adapted G.ad ε4 hδ hδ1 (by positivity) dq v G.v0 G.zord G.dv dn
  have T2 : Tay r2 A R (q + dq) (mm κ μ φ) := by
    rw [← G.vz, hA, hR]
    refine tay_of_adapted G.ad ε4 hδ hδ1 (by positivity) _ v G.v0 G.zord G.dv ?_
    rw [subst_add hs]; exact n1_add G.qK dn K00 (by positivity)
  have nd : nm ρ (dm μ φ) ≤ ENNReal.ofReal 1 := nm_dm hμ zero_le_one G.f1
  have nd2 := (nm_mono ρ le2 _).trans nd
  -- new residual
  set F := EE κ μ (q + dq) φ with hF
  have nF : nm r2 F ≤ ENNReal.ofReal e1 := by
    rw [hF, EE_add_q G.ford, he1]
    exact badd ((nm_mono ρ le2 _).trans nE) (E_bound hμ A10 R0 T1 nd2 G.ford) he (by positivity)
  have nFz : nm r3 (dz F) ≤ ENNReal.ofReal e2 := by
    rw [he2, ENNReal.ofReal_mul (by positivity)]
    exact (dz_bound r2 F δ r20 hδ hδ1).trans (mul_le_mul' le_rfl nF)
  have sF : sw F = F := sw_E G.ford G.fsym
  have nFw : nm r3 (dw F) ≤ ENNReal.ofReal e2 := by
    have : dw F = sw (dz F) := by rw [dz_sw, sw_sw, sF]
    rw [this, nm_sw]; exact nFz
  have ndh : nm r2 (hh κ μ dq φ) ≤ ENNReal.ofReal (3 * (‖κ‖ ^ 2 * (A1 / R ^ 2) + A1)) := h_bound hμ A10 R0 T1 nd2 G.ford
  set H := 3 * (‖κ‖ ^ 2 * (A1 / R ^ 2) + A1) with hH
  have H0 : 0 ≤ H := by rw [hH]; positivity
  have na2 := (nm_mono ρ le2 _).trans (near G.fz)
  have nb2 := (nm_mono ρ le2 _).trans (near nz')
  have li : ‖(μ * μ)⁻¹‖ = 1 := by rw [norm_inv, hl, inv_one]
  have D : Data (μ * μ) r3 e1 e2 h0 w0 (dz φ) (dw φ) (hh κ μ (q + dq) φ) (BB κ μ (q + dq) φ) F (dz F) (dw F) := by
    refine ⟨chainz μ0 G.ford, chainw μ0 G.ford, fw, sw_h G.ford G.fsym μ0, sw_B G.ford G.fsym, sF, ?_, G.h0n, G.w0n,
      ?_, ?_, ?_, ?_, e10, e20, (nm_mono r2 le3 _).trans nF, nFz, nFw⟩
    · exact res_of_average μ0 G.ford fun j hj => by rw [Sf_add_q G.ford]; exact davg j hj
    · rw [K_one]; exact (nm_mono ρ (le3.trans le2) _).trans G.fz
    · rw [K_one]; exact (nm_mono ρ (le3.trans le2) _).trans nz'
    · refine (nm_mono r2 le3 _).trans ?_
      rw [hh_add_q G.ford, show hh κ μ q φ + hh κ μ dq φ - K h0 = (hh κ μ q φ - K h0) + hh κ μ dq φ by ring]
      exact (badd G.hc ndh (by positivity) H0).trans (ENNReal.ofReal_le_ofReal (by linarith))
    · refine (nm_mono r2 le3 _).trans ?_
      have w := bmul ndh (bsub (bK li.le (bmul na2 ((nm_rot r2 hl _).trans nb2) (by norm_num)) zero_le_one)
        (bK hl.le (bmul ((nm_rot r2 hl _).trans na2) nb2 (by norm_num)) zero_le_one) (by norm_num) (by norm_num)) H0
      have ee : hh κ μ (q + dq) φ * (K (μ * μ)⁻¹ * (dz φ * rot (μ * μ) (dw φ)) - K (μ * μ) * (rot (μ * μ) (dz φ) * dw φ)) - K w0 =
          (Wr (μ * μ) (hh κ μ q φ) (dz φ) (dw φ) - K w0) +
          hh κ μ dq φ * (K (μ * μ)⁻¹ * (dz φ * rot (μ * μ) (dw φ)) - K (μ * μ) * (rot (μ * μ) (dz φ) * dw φ)) := by
        rw [hh_add_q G.ford, Wr]; ring
      rw [ee]
      exact (badd G.wc w (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨u, us, un, ur, uo⟩ := inner_step hl hγ hτ hδ hδ1 r30 hd D
  rw [← hU] at un
  -- odd part
  have qe : EvenQ (q + dq) := fun i hi => by rw [map_add, G.qeven i hi, dev i hi, add_zero]
  obtain ⟨pF, ph, pB⟩ := par_all (κ := κ) (μ := μ) (q := q + dq) G.ford G.fodd qe
  have pn : ∀ r X, nm r (par X) ≤ nm r X := fun r X => nm_mult_le r _ _ fun p => by simp
  have half : ‖(1 / 2 : ℂ)‖ ≤ 1 / 2 := by norm_num
  have hh2 : K (1 / 2) + K (1 / 2) = 1 := by rw [← K_one]; exact ext_cf fun p => by simp [cf_K]; split_ifs <;> norm_num
  have pp : ∀ X, par (par X) = X := fun X => ext_cf fun p => by
    simp only [par, cf_mult]; rw [← mul_assoc, ← mul_pow]; norm_num
  set u' := K (1 / 2) * (u - par u) with hu'
  have nu' : nm r5 u' ≤ ENNReal.ofReal U :=
    (bK half (bsub un ((pn _ _).trans un) U0 U0) (by norm_num)).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  have lam0 : μ * μ ≠ 0 := mul_ne_zero μ0 μ0
  have pL : par (Lop (μ * μ) (hh κ μ (q + dq) φ) (BB κ μ (q + dq) φ) u) =
      Lop (μ * μ) (hh κ μ (q + dq) φ) (BB κ μ (q + dq) φ) (par u) := by
    unfold Lop
    rw [hom_par.add, hom_par.add, hom_par.mul, hom_par.mul, hom_par.mul, par_rot, par_rot, par_rot, ph, pB]
  have eL : Lop (μ * μ) (hh κ μ (q + dq) φ) (BB κ μ (q + dq) φ) u' + F =
      K (1 / 2) * ((Lop (μ * μ) (hh κ μ (q + dq) φ) (BB κ μ (q + dq) φ) u + F) -
        par (Lop (μ * μ) (hh κ μ (q + dq) φ) (BB κ μ (q + dq) φ) u + F)) := by
    rw [hom_par.add, pL, pF, hu']
    have a := hom_rot lam0
    have b := hom_rot (inv_ne_zero lam0)
    unfold Lop
    rw [a.K, b.K, a.sub, b.sub]
    linear_combination (-F) * hh2
  set B1 := (16 / ‖h0‖ + 2048 / ‖w0‖) * Mdiv γ τ δ ^ 2 * e1 * e2 with hB1
  have B10 : 0 ≤ B1 := by rw [hB1]; positivity
  have nL : nm r5 (Lop (μ * μ) (hh κ μ (q + dq) φ) (BB κ μ (q + dq) φ) u' + F) ≤ ENNReal.ofReal B1 := by
    rw [eL]
    exact (bK half (bsub ur ((pn _ _).trans ur) B10 B10) (by norm_num)).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  have uo' : ∀ n, Ord n F → Ord n u' := fun n hn => ((uo n hn).sub ((uo n hn).mult _)).K _
  -- order of the new residual
  have oF : ∀ n, Ord n (EE κ μ q φ) → Ord n F := fun n hn => by
    have c0 := dord n hn
    have low : ∀ (c : PowerSeries ℂ) (N : ℕ), (∀ i < N, coeff i c = 0) → Ord N (comp c (mm κ μ φ)) := fun c N hc p hp => by
      rw [cf_comp (mm_ord G.ford)]
      refine sum_eq_zero fun i hi => ?_
      rw [hc i (by have := mem_range.mp hi; omega), zero_mul]
    have o0 : Ord n (QQ κ μ φ dq) := low _ _ fun i hi => c0 i (by omega)
    have o1 : Ord n (QQ κ μ φ (dd dq)) := low _ _ fun i hi => by rw [coeff_dd, c0 _ (by omega), zero_mul]
    have oa : Ord n (Ya κ μ dq φ) := ((o1.mull _).mulr _).sub ((o0.mull _).mulr _)
    have ob : Ord n (Yb κ μ dq φ) := ((o1.mull _).mulr _).add ((o0.mull _).mulr _)
    rw [hF, EE_add_q G.ford]
    exact hn.add ((oa.mult _).add (ob.mult _))
  have ou1 : Ord 1 u' := by
    refine uo' 1 fun p hp => ?_
    have hp0 : p = (0, 0) := Prod.ext (by simp only; omega) (by simp only; omega)
    have := congrArg (fun X => cf X p) pF
    simp only [par, cf_mult, cf_neg, hp0] at this ⊢
    have h2 : (2 : ℂ) * cf F (0, 0) = 0 := by simp at this; linear_combination this
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have T5 : Tay r5 A R (q + dq) (mm κ μ φ) := fun k => (nm_mono r2 (le5.trans le3) _).trans (T2 k)
  have nT := taylor_E hμ A0 R0 T5 ((nm_mono r2 (le5.trans le3) _).trans nd2) G.ford ou1 U0 nu' R1 s3
  refine ⟨dq, u', dev, ?_, ?_, fun n hn => ⟨uo' n (oF n hn), dord n hn⟩, dn, nu', ?_⟩
  · have : sw (par u) = par u := by
      rw [show sw (par u) = par (sw u) from ext_cf fun p => by simp [par, add_comm], us]
    rw [hu', sw_K, hom_sw.sub, us, this]
  · rw [hu', hom_par.K, hom_par.sub, pp]; ring
  · have tot : EE κ μ (q + dq) (φ + u') = (Lop (μ * μ) (hh κ μ (q + dq) φ) (BB κ μ (q + dq) φ) u' + F) +
        (EE κ μ (q + dq) (φ + u') - EE κ μ (q + dq) φ - Lop (μ * μ) (hh κ μ (q + dq) φ) (BB κ μ (q + dq) φ) u') := by
      rw [hF]; ring
    rw [tot]
    exact badd nL nT B10 (by positivity)

end Treschev
