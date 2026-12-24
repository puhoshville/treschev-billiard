import Treschev.Close
import Treschev.StepU
set_option linter.deprecated false

/-! One Newton step. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

variable {κ μ : ℂ} {q : PowerSeries ℂ} {φ u : DS}

/-- A correction u = O_n of χ changes E by O_n. -/
private theorem E_incr_ord (hφ : Ord 1 φ) (hu : Ord 1 u) {n : ℕ} (h : Ord n u) :
    Ord n (EE κ μ q (φ + u) - EE κ μ q φ) := by
  have oα : Ord n (mm κ μ u) := ((h.mult _).add (h.mult _)).K _
  have oβ : Ord n (dm μ u) := ((h.mult _).sub (h.mult _)).K _
  have Q : ∀ c, Ord n (QQ κ μ (φ + u) c - QQ κ μ φ c) := fun c => by
    rw [QQ, QQ, mm_add]; exact comp_incr_ord (mm_ord hφ) (mm_ord hu) oα
  have C : Ord n (CC μ (φ + u) - CC μ φ) := by rw [CC, CC, dm_add]; exact comp_incr_ord (dm_ord hφ) (dm_ord hu) oβ
  have S : Ord n (SS μ (φ + u) - SS μ φ) := by rw [SS, SS, dm_add]; exact comp_incr_ord (dm_ord hφ) (dm_ord hu) oβ
  have p1 := ((Q (dd q)).congr_mul C).mull (kk κ)
  have p2 := ((Q q).congr_mul S).mull ll
  have a : Ord n (Ya κ μ q (φ + u) - Ya κ μ q φ) := by
    have := p1.sub p2; convert this using 1; rw [Ya, Ya]; ring
  have b : Ord n (Yb κ μ q (φ + u) - Yb κ μ q φ) := by
    have := p1.add p2; convert this using 1; rw [Yb, Yb]; ring
  have := (a.mult (fun p => μ ^ ((p.1 : ℤ) - p.2))).add (b.mult (fun p => μ⁻¹ ^ ((p.1 : ℤ) - p.2)))
  convert this using 1
  refine ext_cf fun p => ?_
  simp only [EE, cf_sub, cf_add, cf_rot, cf_mult]; ring

/-- A correction Δq = O_{n+1} of q changes E by O_n. -/
private theorem E_dq_ord (hφ : Ord 1 φ) {dq : PowerSeries ℂ} {n : ℕ} (c0 : ∀ i < n + 1, coeff i dq = 0) : Ord n (EE κ μ dq φ) := by
  have low : ∀ (c : PowerSeries ℂ) (N : ℕ), (∀ i < N, coeff i c = 0) → Ord N (comp c (mm κ μ φ)) := fun c N hc p hp => by
    rw [cf_comp (mm_ord hφ)]
    refine sum_eq_zero fun i hi => ?_
    rw [hc i (by have := mem_range.mp hi; omega), zero_mul]
  have o0 : Ord n (QQ κ μ φ dq) := low _ _ fun i hi => c0 i (by omega)
  have o1 : Ord n (QQ κ μ φ (dd dq)) := low _ _ fun i hi => by rw [coeff_dd, c0 _ (by omega), zero_mul]
  have oa : Ord n (Ya κ μ dq φ) := ((o1.mull _).mulr _).sub ((o0.mull _).mulr _)
  have ob : Ord n (Yb κ μ dq φ) := ((o1.mull _).mulr _).add ((o0.mull _).mulr _)
  exact (oa.mult _).add (ob.mult _)

private theorem Phi_add (x y : ℂ) (F G : DS) : Phi x y (F + G) = Phi x y F + Phi x y G := by
  ext N; simp [Phi, add_mul, sum_add_distrib]

/-- The radius loses at most the factor 3, and at least δ/2 of itself. -/
private theorem exp_facts {δ : ℝ} (h : 0 < δ) (h1 : δ ≤ 1) :
    1 / 3 ≤ Real.exp (-δ) ∧ Real.exp (-δ) ≤ 1 ∧ δ / 2 ≤ 1 - Real.exp (-δ) := by
  have p := Real.exp_pos (-δ)
  refine ⟨?_, Real.exp_le_one_iff.mpr (by linarith), ?_⟩
  · calc (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := by
          rw [one_div]; exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      _ = Real.exp (-1) := (Real.exp_neg 1).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · have a := Real.add_one_le_exp δ
    have e : Real.exp δ * Real.exp (-δ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith

private theorem radius {r δ : ℝ} (hr : 0 < r) (h : 0 < δ) (h1 : δ ≤ 1) :
    r / 3 ≤ r * Real.exp (-δ) ∧ r * Real.exp (-δ) ≤ r ∧ r * Real.exp (-δ) + r * δ / 2 ≤ r := by
  obtain ⟨a, b, c⟩ := exp_facts h h1
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- All constants of the step are below c = 10⁸ k⁵ C₁ C₂² / b. -/
private theorem step_const {k C1 C2 b c : ℝ} (hk : 1 ≤ k) (h1 : 1 ≤ C1) (h2 : 1 ≤ C2) (hb : 0 < b) (hb1 : b ≤ 1 / 2)
    (hc : c = 10 ^ 8 * (k ^ 5 * C1 * C2 ^ 2) / b) :
    1 ≤ c ∧ 675000 ≤ b * c ∧ 2000 * k ^ 2 * C2 ≤ c ∧ 82000000 * k * C2 ≤ c ∧
      9 * C2 * (321 * k) ^ 2 + 120 * k * C1 * (k * C2 * (321 * k)) ^ 2 ≤ c := by
  have ec : b * c = 10 ^ 8 * (k ^ 5 * C1 * C2 ^ 2) := by rw [hc]; field_simp
  have m : ∀ i j l, i ≤ 5 → j ≤ 1 → l ≤ 2 → k ^ i * C1 ^ j * C2 ^ l ≤ k ^ 5 * C1 * C2 ^ 2 := fun i j l hi hj hl => by
    calc _ ≤ k ^ 5 * C1 ^ 1 * C2 ^ 2 := by gcongr
      _ = _ := by rw [pow_one]
  have a0 := m 0 0 0 (by omega) (by omega) (by omega)
  have a1 := m 2 0 1 (by omega) (by omega) (by omega)
  have a2 := m 1 0 1 (by omega) (by omega) (by omega)
  have a3 := m 2 0 1 (by omega) (by omega) (by omega)
  set M := k ^ 5 * C1 * C2 ^ 2 with hM
  norm_num at a0 a1 a2 a3
  have c2 : 2 * (10 ^ 8 * M) ≤ c := by
    rw [hc, le_div_iff₀ hb]; nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  have e : 9 * C2 * (321 * k) ^ 2 + 120 * k * C1 * (k * C2 * (321 * k)) ^ 2 = 927369 * (k ^ 2 * C2) + 12364920 * M := by rw [hM]; ring
  rw [e]; linarith

/-- The bookkeeping of the step: the powers of r⁻¹, δ⁻¹, T = δ^{-τ} are at most r⁻¹ δ⁻⁷ T². Here t is the change of β from Δq,
e₁ bounds the error after the first correction, U bounds u, and k U bounds m_u and d_u. -/
private theorem step_num {k C1 C2 b c r δ ε T D t e1 U : ℝ} (hk : 1 ≤ k) (h1 : 1 ≤ C1) (h2 : 1 ≤ C2) (hb : 0 < b) (hb1 : b ≤ 1 / 2)
    (hc : c = 10 ^ 8 * (k ^ 5 * C1 * C2 ^ 2) / b) (r0 : 0 < r) (hr : r ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : 1 ≤ T) (hε : 0 ≤ ε)
    (hD : D = c * (r⁻¹ * δ⁻¹ ^ 7 * T ^ 2)) (hs : D * ε ≤ 1) (ht : t = 675000 * (r⁻¹ * δ⁻¹ ^ 5) * ε)
    (he : e1 = 321 * k * δ⁻¹ ^ 2 * ε) (hU : U = C2 * T * e1) :
    9375 / δ ^ 5 * (8 * r * ε) = (r / 3) ^ 2 * t ∧ t ≤ b ∧ t ≤ D * ε ∧ k * U ≤ r / 3 * δ / 2 ∧ U ≤ D * ε ∧
      9375 / δ ^ 5 * U ≤ r / 27 * (D * ε) ∧
      U * (9 * r⁻¹ * δ⁻¹ * e1) + 40 * k * C1 * (3 * r⁻¹) * (k * U) ^ 2 ≤ D * ε ^ 2 := by
  obtain ⟨c1, cb, cy, cw, ce⟩ := step_const hk h1 h2 hb hb1 hc
  set x := r⁻¹ with hx
  set y := δ⁻¹ with hy
  have x1 : 1 ≤ x := one_le_inv_iff₀.mpr ⟨r0, hr⟩
  have y1 : 1 ≤ y := one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩
  have xr : x * r = 1 := inv_mul_cancel₀ r0.ne'
  have yδ : y * δ = 1 := inv_mul_cancel₀ hδ.ne'
  have pw : ∀ {A : ℝ} (i j l : ℕ), 0 ≤ A → A ≤ c → i ≤ 1 → j ≤ 7 → l ≤ 2 → A * (x ^ i * y ^ j * T ^ l) * ε ≤ D * ε :=
    fun {A} i j l hA hAc hi hj hl => by
      rw [hD]
      calc _ ≤ c * (x ^ 1 * y ^ 7 * T ^ 2) * ε := by gcongr
        _ = _ := by rw [pow_one]
  have d5 : 9375 / δ ^ 5 = 9375 * y ^ 5 := by rw [hy]; field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, hx, hy]; field_simp; ring
  · have h := (pw 1 5 0 (A := 675000 / b) (by positivity) (by rw [div_le_iff₀ hb]; linarith) le_rfl (by omega) (by omega)).trans hs
    have : t = b * (675000 / b * (x ^ 1 * y ^ 5 * T ^ 0) * ε) := by rw [ht]; field_simp
    rw [this]; exact mul_le_of_le_one_right hb.le h
  · have h := pw 1 5 0 (A := 675000) (by positivity) (by nlinarith) le_rfl (by omega) (by omega)
    rwa [pow_one, pow_zero, mul_one, ← ht] at h
  · have h := (pw 1 3 1 (A := 2000 * k ^ 2 * C2) (by positivity) cy le_rfl (by omega) (by omega)).trans hs
    have a : k * U = 321 / 2000 * (r * δ) * (2000 * k ^ 2 * C2 * (x ^ 1 * y ^ 3 * T ^ 1) * ε) := by
      rw [hU, he]
      linear_combination (-(321 * k ^ 2 * C2 * T * y ^ 2 * ε) * (y * δ)) * xr - (321 * k ^ 2 * C2 * T * y ^ 2 * ε) * yδ
    have a2 : k * U ≤ 321 / 2000 * (r * δ) * 1 := by rw [a]; gcongr
    linarith [show 0 ≤ r * δ by positivity]
  · have h := pw 0 2 1 (A := 321 * k * C2) (by positivity) (by nlinarith [mul_pos (by linarith : 0 < k) (by linarith : 0 < C2)])
      (by omega) (by omega) (by omega)
    refine le_trans (le_of_eq ?_) h
    rw [hU, he]; ring
  · have h := pw 1 7 1 (A := 82000000 * k * C2) (by positivity) cw le_rfl le_rfl (by omega)
    have a : 9375 / δ ^ 5 * U = r / 27 * (81253125 * (k * C2 * (x * y ^ 7 * T) * ε)) := by
      rw [d5, hU, he]
      linear_combination (-(3009375 * C2 * T * k * y ^ 7 * ε)) * xr
    have z : 0 ≤ k * C2 * (x * y ^ 7 * T) * ε := by positivity
    rw [pow_one, pow_one] at h
    rw [a]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have z1 : x ^ 1 * y ^ 5 * T ^ 1 ≤ x ^ 1 * y ^ 7 * T ^ 2 := by gcongr <;> omega
    have z2 : x ^ 1 * y ^ 4 * T ^ 2 ≤ x ^ 1 * y ^ 7 * T ^ 2 := by gcongr; omega
    have h := pw 1 7 2 (by positivity) ce le_rfl le_rfl le_rfl
    calc _ = (9 * C2 * (321 * k) ^ 2 * (x ^ 1 * y ^ 5 * T ^ 1) +
            120 * k * C1 * (k * C2 * (321 * k)) ^ 2 * (x ^ 1 * y ^ 4 * T ^ 2)) * ε ^ 2 := by rw [hU, he]; ring
      _ ≤ (9 * C2 * (321 * k) ^ 2 * (x ^ 1 * y ^ 7 * T ^ 2) +
            120 * k * C1 * (k * C2 * (321 * k)) ^ 2 * (x ^ 1 * y ^ 7 * T ^ 2)) * ε ^ 2 := by gcongr
      _ = (9 * C2 * (321 * k) ^ 2 + 120 * k * C1 * (k * C2 * (321 * k)) ^ 2) * (x ^ 1 * y ^ 7 * T ^ 2) * ε * ε := by ring
      _ ≤ D * ε * ε := by gcongr
      _ = _ := by ring

private theorem near_one {r t : ℝ} {F : DS} (ht : 0 ≤ t) (h : nm r (F - 1) ≤ ENNReal.ofReal t) : nm r F ≤ ENNReal.ofReal (1 + t) := by
  rw [← K_one] at h; have := bnear h ht; rwa [norm_one] at this

/-- Closeness after the correction of the table. -/
private theorem St.table {θ r β δ x t : ℝ} {q dq : PowerSeries ℂ} {φ : DS} (s : St θ q φ r β) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (dev : EvenQ dq) (dord : ∀ i < 4, coeff i dq = 0) (dn : n1 r dq ≤ ENNReal.ofReal x) (ht : 0 ≤ t)
    (h : 9375 / δ ^ 5 * x ≤ (r / 3) ^ 2 * t) : St θ (q + dq) φ (r * Real.exp (-δ)) (β + t) := by
  have r0 := s.rpos
  obtain ⟨E3, E1, -⟩ := exp_facts hδ hδ1
  have r1l : r / 3 ≤ r * Real.exp (-δ) := by nlinarith
  have r10 : 0 < r * Real.exp (-δ) := by linarith
  have β0 : 0 ≤ β := r0.le.trans s.rle
  have s0 := s.mono r10 (mul_le_of_le_one_right r0.le E1) le_rfl
  have s1 := s.mono r10 (mul_le_of_le_one_right r0.le E1) (show β ≤ β + t by linarith)
  have esub : q + dq - q0 θ = (q - q0 θ) + dq := by ring
  refine ⟨r10, s1.rle, fun i hi => by rw [map_add, s.even i hi, dev i hi, add_zero], fun i hi => ?_, s.odd, s.sym, s.ford,
    s.norm, ?_, s1.fn⟩
  · rw [esub, map_add, s.qord i hi, dord i hi, add_zero]
  · have w : wn (r * Real.exp (-δ)) (emb dq) ≤ ENNReal.ofReal ((r * Real.exp (-δ)) ^ 2 * t) := by
      refine (wn_loss r0.le hδ hδ1 _).trans ?_
      rw [← n1_emb]
      refine (mul_le_mul' le_rfl dn).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (h.trans (by gcongr))
    rw [esub, map_add]
    refine (wn_add _ _ _).trans ((add_le_add s0.qn w).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Closeness after the correction of the conjugacy. -/
private theorem St.conj {θ r β δ U t : ℝ} {q q' : PowerSeries ℂ} {φ u : DS} (s : St θ q' φ (r * Real.exp (-δ)) β)
    (s' : St θ q φ (r * Real.exp (-δ)) (β + t)) (hr : 0 ≤ r) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (us : Sym u) (uo : OddS u) (u3 : Ord 3 u) (un : Phi 1 1 (mm (ka θ) (mu θ) u) = 0) (nu : nm r u ≤ ENNReal.ofReal U)
    (ht : 0 ≤ t) (h : 9375 / δ ^ 5 * U ≤ r * Real.exp (-δ) * t) :
    St θ q (φ + u) (r * Real.exp (-δ)) (β + t) := by
  have esub : φ + u - chi0 = (φ - chi0) + u := by ring
  have r0 := s.rpos
  have β0 : 0 ≤ β := r0.le.trans s.rle
  refine ⟨r0, s'.rle, s'.even, s'.qord, fun p hp => by rw [cf_add, s.odd p hp, uo p hp, add_zero],
    fun p => by rw [cf_add, cf_add, s.sym p, us p], by rw [esub]; exact s.ford.add u3, ?_, s'.qn, ?_⟩
  · rw [mm_add, Phi_add, s.norm, un, add_zero]
  · have w : wn (r * Real.exp (-δ)) u ≤ ENNReal.ofReal (r * Real.exp (-δ) * t) := by
      refine (wn_loss hr hδ hδ1 u).trans ((mul_le_mul' le_rfl nu).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h
    rw [esub]
    refine (wn_add _ _ _).trans ((add_le_add s.fn w).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- The error of (q,χ+u) on radius s, from the linear part L and the Taylor remainder. -/
private theorem Conseq.new_error {θ r ϱ s β C U L : ℝ} {q : PowerSeries ℂ} {φ u : DS} (cp : Conseq θ q φ r β C) (hC : 0 ≤ C) (r0 : 0 < r)
    (r1 : r ≤ 1) (ϱ0 : 0 < ϱ) (sϱ : s ≤ ϱ) (hφ : Ord 1 φ) (hu : Ord 1 u) (U0 : 0 ≤ U) (L0 : 0 ≤ L)
    (v2 : (‖ka θ‖ + 1) * U ≤ 1 / 2) (vr : ϱ + (‖ka θ‖ + 1) * U ≤ r) (nu : nm ϱ u ≤ ENNReal.ofReal U)
    (nL : nm s (Lop (mu θ * mu θ) (hh (ka θ) (mu θ) q φ) (BB (ka θ) (mu θ) q φ) u + EE (ka θ) (mu θ) q φ) ≤ ENNReal.ofReal L) :
    nm s (EE (ka θ) (mu θ) q (φ + u)) ≤ ENNReal.ofReal (L + 40 * (‖ka θ‖ + 1) * C * r⁻¹ * ((‖ka θ‖ + 1) * U) ^ 2) := by
  have k0 := norm_nonneg (ka θ)
  have v0 : 0 ≤ (‖ka θ‖ + 1) * U := by positivity
  have le : ∀ F, nm ϱ F ≤ nm r F := nm_mono r (by linarith)
  have nmu : nm ϱ (mm (ka θ) (mu θ) u) ≤ ENNReal.ofReal ((‖ka θ‖ + 1) * U) :=
    (nm_mm mu_norm U0 nu).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have ndu : nm ϱ (dm (mu θ) u) ≤ ENNReal.ofReal ((‖ka θ‖ + 1) * U) :=
    (nm_dm mu_norm U0 nu).trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  have nT := taylor_E mu_norm hφ hu hC (one_le_inv_iff₀.mpr ⟨r0, r1⟩) v0 v2 ((le _).trans cp.d1)
    nmu ndu ((le _).trans cp.q0') ((le _).trans cp.q1) ((le _).trans cp.q2)
    (cp.rem0 ϱ0 v0 vr (mm_ord hu) nmu) (cp.rem1 ϱ0 v0 vr (mm_ord hu) nmu)
  have := badd nL ((nm_mono ϱ sϱ _).trans nT) L0 (by positivity)
  convert this using 2; ring

private theorem first_num {k r r' δ ε e : ℝ} (hk : 1 ≤ k) (r0 : 0 < r) (hr : r / 3 ≤ r') (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (he : 0 ≤ e) : ε + 40 * k * (8 * r * ε / (r * δ ^ 2)) ≤ 321 * k * δ⁻¹ ^ 2 * ε ∧
      3 / (r' * δ) * e ≤ 9 * r⁻¹ * δ⁻¹ * e ∧ r'⁻¹ ≤ 3 * r⁻¹ := by
  have r1 : 0 < r' := by linarith
  have x : r'⁻¹ ≤ 3 * r⁻¹ := by
    calc r'⁻¹ ≤ (r / 3)⁻¹ := inv_anti₀ (by positivity) hr
      _ = _ := by rw [inv_div, div_eq_mul_inv]
  refine ⟨?_, ?_, x⟩
  · have a : 40 * k * (8 * r * ε / (r * δ ^ 2)) = 320 * (k * δ⁻¹ ^ 2 * ε) := by field_simp; ring
    have b : 1 * ε ≤ k * δ⁻¹ ^ 2 * ε := by
      gcongr; exact one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ (one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩))
    rw [a]; linarith
  · calc 3 / (r' * δ) * e = 3 * r'⁻¹ * δ⁻¹ * e := by field_simp
      _ ≤ 3 * (3 * r⁻¹) * δ⁻¹ * e := by gcongr
      _ = _ := by ring

/-- **Proposition 4.2.** One step, including the closeness of the new pair. Here D = C r⁻¹ δ^{-7-2τ}. -/
theorem newton_step (θ γ τ : ℝ) (hθ : Real.cos (θ / 2) ≠ 0) (hγ : 0 < γ) (hτ : 0 < τ) (hd : Dio (mu θ * mu θ) γ τ) :
    ∃ C b : ℝ, 1 ≤ C ∧ 0 < b ∧ b ≤ 1 / 2 ∧ ∀ (q : PowerSeries ℂ) (φ : DS) (r β δ ε D : ℝ), St θ q φ r β → β ≤ b →
      Ord 3 (EE (ka θ) (mu θ) q φ) → nm r (EE (ka θ) (mu θ) q φ) ≤ ENNReal.ofReal ε → 0 ≤ ε → 0 < δ → δ ≤ 1 →
      D = C * (r⁻¹ * δ⁻¹ ^ 7 * (δ ^ (-τ)) ^ 2) → D * ε ≤ 1 →
      ∃ (dq : PowerSeries ℂ) (u : DS), St θ (q + dq) (φ + u) (r * Real.exp (-(3 * δ))) (β + D * ε) ∧
        n1 r dq ≤ ENNReal.ofReal (8 * r * ε) ∧ nm (r * Real.exp (-(3 * δ))) u ≤ ENNReal.ofReal (D * ε) ∧
        Ord 3 (EE (ka θ) (mu θ) (q + dq) (φ + u)) ∧
        nm (r * Real.exp (-(3 * δ))) (EE (ka θ) (mu θ) (q + dq) (φ + u)) ≤ ENNReal.ofReal (D * ε ^ 2) := by
  obtain ⟨C1, b, hC1, hb, hb1, CQ⟩ := conseq hθ (om0_ne hθ hγ hd)
  obtain ⟨C2, hC2, US⟩ := u_step θ γ τ hθ hγ hτ hd
  set k := ‖ka θ‖ + 1 with hk
  have k1 : 1 ≤ k := by have := norm_nonneg (ka θ); linarith
  refine ⟨10 ^ 8 * (k ^ 5 * C1 * C2 ^ 2) / b, b, (step_const k1 hC1 hC2 hb hb1 rfl).1, hb, hb1, ?_⟩
  intro q φ r β δ ε D s hβ oE nE hε hδ hδ1 hD hs
  have r0 := s.rpos
  have rβ := s.rle
  have β0 : 0 ≤ β := r0.le.trans rβ
  have le : ∀ {x y : ℝ}, x ≤ y → ENNReal.ofReal x ≤ ENNReal.ofReal y := ENNReal.ofReal_le_ofReal
  have μ0 := mu_ne (θ := θ)
  have hφ := s.ord
  have hexp : r * Real.exp (-(3 * δ)) = r * Real.exp (-δ) * Real.exp (-δ) * Real.exp (-δ) := by
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have T1 : 1 ≤ δ ^ (-τ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  set t := 675000 * (r⁻¹ * δ⁻¹ ^ 5) * ε with ht
  set e1 := 321 * k * δ⁻¹ ^ 2 * ε with he1
  set U := C2 * δ ^ (-τ) * e1 with hU
  obtain ⟨n1', n2, n3, n4, n5, n6, n7⟩ := step_num k1 hC1 hC2 hb hb1 rfl r0 (by linarith) hδ hδ1 T1 hε hD hs ht he1 hU
  have t0 : 0 ≤ t := by positivity
  have e10 : 0 ≤ e1 := by positivity
  have U0 : 0 ≤ U := by positivity
  have Dε : 0 ≤ D * ε := t0.trans n3
  -- radii
  rw [hexp]
  set r1 := r * Real.exp (-δ) with hr1
  set r2 := r1 * Real.exp (-δ) with hr2
  set r3 := r2 * Real.exp (-δ) with hr3
  obtain ⟨r1l, le1, -⟩ := radius r0 hδ hδ1
  have r10 : 0 < r1 := lt_of_lt_of_le (by positivity) r1l
  obtain ⟨r2l, le2, gap⟩ := radius r10 hδ hδ1
  have r20 : 0 < r2 := lt_of_lt_of_le (by positivity) r2l
  obtain ⟨r3l, le3, -⟩ := radius r20 hδ hδ1
  have r30 : 0 < r3 := lt_of_lt_of_le (by positivity) r3l
  obtain ⟨m1, m2, m3⟩ := first_num k1 r0 r1l hδ hδ1 hε e10
  -- correction of the table
  have cq := CQ q φ r β s (by linarith)
  obtain ⟨dq, dev, dord, davg, dn⟩ := q_step cq.ad μ0 hφ ((near_one β0 cq.fw).trans (le (by linarith))) hε nE oE
  have nEd := EE_dq cq.ad mu_norm hφ (by linarith) cq.d1 hδ hδ1 (by positivity) dn
  set F := EE (ka θ) (mu θ) (q + dq) φ with hF
  have eF : F = EE (ka θ) (mu θ) q φ + EE (ka θ) (mu θ) dq φ := EE_add_q hφ q dq
  have oF : Ord 3 F := by rw [eF]; exact oE.add (E_dq_ord hφ dord)
  have nF : nm r1 F ≤ ENNReal.ofReal e1 := by
    rw [eF]
    exact (badd ((nm_mono r le1 _).trans nE) nEd hε (by positivity)).trans (le m1)
  have nFz : nm r2 (dz F) ≤ ENNReal.ofReal (9 * r⁻¹ * δ⁻¹ * e1) := by
    refine (dz_bound r1 F δ r10 hδ hδ1).trans ((mul_le_mul' le_rfl nF).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact le m2
  have S1 : St θ (q + dq) φ r1 (β + t) := s.table hδ hδ1 dev dord dn t0 n1'.le
  have cp := CQ (q + dq) φ r1 (β + t) S1 (by linarith)
  -- correction of the conjugacy
  obtain ⟨u, us, uo, u3, un, nu, nL⟩ := US (q + dq) φ r1 δ e1 (9 * r⁻¹ * δ⁻¹ * e1) r10 hδ hδ1 s.sym s.odd s.norm S1.even
    davg (cp.fz.trans (le (by linarith))) (cp.fw.trans (le (by linarith))) cp.om e10 (by positivity) oF nF nFz
  have hu : Ord 1 u := u3.mono (by omega)
  have v0 : 0 ≤ k * U := by positivity
  have rδ : r / 3 * δ ≤ r1 * δ := mul_le_mul_of_nonneg_right r1l hδ.le
  have v2 : k * U ≤ 1 / 2 := by have := mul_le_mul (by linarith : r ≤ 1) hδ1 hδ.le zero_le_one; linarith
  have vr : r2 + k * U ≤ r1 := by linarith
  have nE' := cp.new_error (by linarith) r10 (by linarith) r20 le3 hφ hu U0 (by positivity) v2 vr nu nL
  -- the new pair
  refine ⟨dq, u, ?_, dn, (nm_mono r2 le3 _).trans (nu.trans (le n5)), ?_, ?_⟩
  · exact (s.mono r30 (le3.trans (le2.trans le1)) le_rfl).conj (S1.mono r30 (le3.trans le2) (by linarith)) r20.le hδ hδ1 us uo u3 un nu Dε
      (n6.trans (mul_le_mul_of_nonneg_right (by linarith) Dε))
  · have := (E_incr_ord (κ := ka θ) (μ := mu θ) (q := q + dq) hφ hu u3).add oF
    rwa [← hF, sub_add_cancel] at this
  · refine nE'.trans (le (le_trans ?_ n7))
    rw [← hk]; gcongr

end Treschev
