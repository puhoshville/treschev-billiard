import Treschev.Germ
set_option linter.deprecated false

/-! The starting approximation: q of degree 4, φ of degree 3, E = O₅, and all hypotheses on small radii. -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

theorem par_of_odd {φ : DS} (h : OddS φ) : par φ = -φ := ext_cf fun p => by
  rw [par, cf_mult, cf_neg]
  rcases Nat.even_or_odd (p.1 + p.2) with e | o
  · rw [h p e]; simp
  · rw [o.neg_one_pow]; ring
theorem even_of_par {F : DS} (h : par F = -F) : OddS F := fun p hp => by
  have := congrArg (fun F => cf F p) h
  simp only [par, cf_mult, cf_neg, hp.neg_one_pow, one_mul] at this
  have h2 : (2 : ℂ) * cf F p = 0 := by linear_combination this
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem dio_ne {lam : ℂ} {γ τ : ℝ} (hγ : 0 < γ) (hd : Dio lam γ τ) (s : ℤ) (hs : s ≠ 0) : lam ^ s ≠ 1 := fun h => by
  have := hd s hs
  rw [h, sub_self, norm_zero] at this
  have q : (0 : ℝ) < |(s : ℝ)| := abs_pos.mpr (by exact_mod_cast hs)
  have : 0 < γ * |(s : ℝ)| ^ (-τ) := by positivity
  linarith

set_option maxHeartbeats 1600000 in
theorem start_base {κ μ : ℂ} {γ τ : ℝ} (μ0 : μ ≠ 0) (hκ : κ * (μ + μ⁻¹) = 1) (hγ : 0 < γ) (hd : Dio (μ * μ) γ τ) :
    ∃ (q : PowerSeries ℂ) (φ : DS), Sym φ ∧ OddS φ ∧ Nrm φ ∧ EvenQ q ∧ coeff 0 q = 1 ∧ Cv φ ∧ Cv (emb q) ∧ Ord 5 (EE κ μ q φ) := by
  have κ0 : κ ≠ 0 := by rintro rfl; simp at hκ
  have l0 : μ * μ ≠ 0 := mul_ne_zero μ0 μ0
  set c2 : ℂ := 2 - (μ + μ⁻¹) ^ 2 / 2 with hc2
  set q1 : PowerSeries ℂ := 1 + PowerSeries.C c2 * X ^ 2 with hq1
  have cq1 : ∀ i, coeff i q1 = (if i = 0 then 1 else 0) + c2 * (if i = 2 then 1 else 0) := fun i => by
    rw [hq1, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  have M1 : ∀ q : PowerSeries ℂ, coeff 0 q = 1 → coeff 2 q = c2 → mlt κ (μ * μ) q 1 = 0 := fun q a b => by
    rw [mlt, Aq, a, b, hc2, zpow_one, zpow_one, mul_inv]
    have hi : μ * μ⁻¹ = 1 := mul_inv_cancel₀ μ0
    set ν := μ⁻¹
    linear_combination (κ * (μ + ν) + 1) * (1 - (μ * μ + ν * ν + 2) / 4) * hκ - 2 * κ ^ 2 * hi
  set L : DS := zz + ww with hL
  have cL : ∀ p : ℕ × ℕ, cf L p = if p.1 + p.2 = 1 then ((1 : ℕ).choose p.1 : ℂ) else 0 := fun p => by
    have := cf_lin_pow 1 p; rwa [pow_one] at this
  have oL : Ord 1 L := fun p hp => by rw [cL, if_neg (by omega)]
  have sL : sw L = L := ext_cf fun p => by
    rw [cf_sw, cL, cL]; simp only [Prod.fst_swap, Prod.snd_swap, add_comm p.2]
    split_ifs with h
    · have : p.1 = 0 ∧ p.2 = 1 ∨ p.1 = 1 ∧ p.2 = 0 := by omega
      rcases this with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> simp
    · rfl
  set E1 := EE κ μ q1 L with hE1
  have sE : ∀ p : ℕ × ℕ, cf E1 p.swap = cf E1 p := fun p => by rw [← cf_sw, hE1, sw_E oL sL]
  set c4 : ℂ := -(4 / 3) * cf E1 (2, 1) with hc4
  set M3 := mlt κ (μ * μ) q1 3
  have q10 : coeff 0 q1 = 1 := by rw [cq1]; simp
  have m1 : mlt κ (μ * μ) q1 1 = 0 := M1 q1 q10 (by rw [cq1]; simp)
  have hM3 : M3 ≠ 0 := mlt_ne hγ hd l0 q10 m1 (by norm_num) (by norm_num)
  set c3 : ℂ := -(cf E1 (3, 0) + κ / 2 * (μ ^ (3 : ℤ) + μ⁻¹ ^ (3 : ℤ)) * (c4 * 4) * (1 / 8)) / M3 with hc3
  set u : DS := K c3 * (zz ^ 3 + ww ^ 3) with hu
  have cu : ∀ p : ℕ × ℕ, cf u p = c3 * ((if p = (3, 0) then 1 else 0) + if p = (0, 3) then 1 else 0) := fun p => by
    rw [hu, cf_K_mul, cf_add, cf_Xpow, cf_wpow]
  have ou : Ord 3 u := fun p hp => by
    rw [cu, if_neg (by rintro rfl; simp at hp), if_neg (by rintro rfl; simp at hp)]; ring
  set dq : PowerSeries ℂ := PowerSeries.C c4 * X ^ 4 with hdq
  have cdq : ∀ i, coeff i dq = c4 * (if i = 4 then 1 else 0) := fun i => by
    rw [hdq, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  have ld : ∀ i < 3 + 1, coeff i dq = 0 := fun i hi => by rw [cdq, if_neg (by omega), mul_zero]
  have nrm : Nrm (L + u) := by
    refine ⟨oL.add (ou.mono (by omega)), ?_, ?_⟩
    · rw [cf_add, cL, ou (1, 0) (by simp)]; simp
    · rw [cf_add, cL, ou (0, 1) (by simp)]; simp
  have even : EvenQ (q1 + dq) := fun i hi => by
    rw [map_add, cq1, cdq, if_neg (by rintro rfl; exact absurd hi (by decide)), if_neg (by rintro rfl; exact absurd hi (by decide)),
      if_neg (by rintro rfl; exact absurd hi (by decide))]; ring
  have odd : OddS (L + u) := fun p hp => by
    rw [cf_add, cL, cu, if_neg (by intro h; rw [h] at hp; exact absurd hp (by decide)),
      if_neg (by rintro rfl; exact absurd hp (by decide)), if_neg (by rintro rfl; exact absurd hp (by decide))]; ring
  have Q0 : coeff 0 (q1 + dq) = 1 := by rw [map_add, q10, cdq]; simp
  have m1' : mlt κ (μ * μ) (q1 + dq) 1 = 0 := M1 _ Q0 (by rw [map_add, cq1, cdq]; simp)
  refine ⟨q1 + dq, L + u, fun p => ?_, odd, nrm, even, Q0, (cv_X.add cv_ww).add ((cv_K _).mul ((cv_X.pow 3).add (cv_ww.pow 3))), ?_, ?_⟩
  · rw [show cf (L + u) p.swap = cf L p.swap + cf u p.swap from cf_add _ _ _, show cf (L + u) p = cf L p + cf u p from cf_add _ _ _,
      ← cf_sw L, sL, cu, cu]
    rcases p with ⟨a, b⟩
    simp only [Prod.swap_prod_mk, Prod.mk.injEq, and_comm]; ring
  · have eC : ∀ c : ℂ, emb (PowerSeries.C c) = K c := fun c => ext_cf fun p => by
      rw [cf_emb, cf_K, PowerSeries.coeff_C]
      rcases p with ⟨a, b⟩
      by_cases h : a = 0 <;> by_cases h' : b = 0 <;> simp [h, h']
    have eX : emb (X : PowerSeries ℂ) = zz := by rw [emb_comp, comp_X ord_X]
    rw [hq1, hdq, map_add, map_add, map_one, map_mul, map_mul, map_pow, map_pow, eC, eC, eX]
    exact (cv_one.add ((cv_K _).mul (cv_X.pow 2))).add ((cv_K _).mul (cv_X.pow 4))
  · have eo : OddS (EE κ μ (q1 + dq) (L + u)) := even_of_par (par_all nrm.o (par_of_odd odd) even).1
    intro p hp
    have cases4 : p.1 + p.2 = 1 ∨ p.1 + p.2 = 3 ∨ Even (p.1 + p.2) := by
      have : p.1 + p.2 = 0 ∨ p.1 + p.2 = 1 ∨ p.1 + p.2 = 2 ∨ p.1 + p.2 = 3 ∨ p.1 + p.2 = 4 := by omega
      rcases this with h | h | h | h | h
      · exact Or.inr (Or.inr (h ▸ by decide))
      · exact Or.inl h
      · exact Or.inr (Or.inr (h ▸ by decide))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (h ▸ by decide))
    rcases cases4 with h | h | h
    · rw [E_deg1 μ0 hκ (even 1 (by decide)) nrm h]
      have : (p.1 : ℤ) - p.2 = 1 ∨ (p.1 : ℤ) - p.2 = -1 := by omega
      rcases this with e | e
      · rw [e, m1', zero_mul]
      · rw [e, mlt_neg, m1', zero_mul]
    · have ll := lead_all (κ := κ) (q := q1) (φ := L) (u := u) (dq := dq) μ0 hκ (by norm_num) oL nrm ou ld h
      rw [ll, cdq, if_pos rfl]
      have hh : κ * (μ + μ⁻¹) = 1 := hκ
      have s3 : M3 * c3 = -(cf E1 (3, 0) + κ / 2 * (μ ^ (3 : ℤ) + μ⁻¹ ^ (3 : ℤ)) * (c4 * 4) * (1 / 8)) := by rw [hc3]; field_simp
      have : p = (3, 0) ∨ p = (2, 1) ∨ p = (1, 2) ∨ p = (0, 3) := by
        rcases p with ⟨a, b⟩; simp only [Prod.mk.injEq] at h ⊢; omega
      rcases this with rfl | rfl | rfl | rfl
      · rw [cu]; simp only [Nat.choose_self]
        rw [show ((3 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = 3 by norm_num]
        simp only [if_true, Prod.mk.injEq]; norm_num
        norm_num at s3
        linear_combination s3
      · rw [cu, show ((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = 1 by norm_num, m1, zpow_one, zpow_one,
          show Nat.choose 3 2 = 3 by decide]
        simp only [Prod.mk.injEq]; norm_num
        linear_combination (3 / 4 * c4) * hh + 3 / 4 * hc4
      · rw [cu, show ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = -1 by norm_num, mlt_neg, m1, inv_zpow', zpow_neg_one, neg_neg, zpow_one,
          show Nat.choose 3 1 = 3 by decide, show ((1 : ℕ), (2 : ℕ)) = Prod.swap (2, 1) from rfl, sE]
        simp only [Prod.swap_prod_mk, Prod.mk.injEq]; norm_num
        linear_combination (3 / 4 * c4) * hh + 3 / 4 * hc4
      · rw [cu, show ((0 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) = -3 by norm_num, mlt_neg, show ((0 : ℕ), (3 : ℕ)) = Prod.swap (3, 0) from rfl, sE,
          inv_zpow', neg_neg, show μ ^ (-3 : ℤ) = μ⁻¹ ^ (3 : ℤ) by rw [inv_zpow']]
        simp only [Prod.swap_prod_mk, Prod.mk.injEq]
        norm_num
        norm_num at s3
        linear_combination s3
    · exact eo p h

theorem cv_vS {φ : DS} (h : Cv φ) (θ : ℝ) : Cv (emb (vS φ θ)) := by
  have cm : Cv (mm (ka θ) (mu θ) φ) := (cv_K _).mul ((h.rot (by rw [norm_inv, mu_norm, inv_one])).add (h.rot mu_norm))
  rw [mm_eq] at cm
  obtain ⟨r, hr, a⟩ := cm
  exact ⟨r, hr, by rw [← n1_emb]; exact ne_top_of_le_ne_top a (n1_dgs r _)⟩

/-- **The start.** All hypotheses hold with defect O(s) and error O(s⁵) on every small radius s. -/
theorem start_St {θ γ τ : ℝ} (hθ : Real.cos (θ / 2) ≠ 0) (hγ : 0 < γ) (hd : Dio (mu θ * mu θ) γ τ) (hκ : ka θ * (mu θ + (mu θ)⁻¹) = 1) :
    ∃ (q : PowerSeries ℂ) (φ : DS) (h0 w0 : ℂ) (r L : ℝ), coeff 0 q = 1 ∧ h0 ≠ 0 ∧ w0 ≠ 0 ∧ 0 < r ∧ 0 ≤ L ∧ ∀ s, 0 < s → s ≤ r →
      St θ 5 1 h0 w0 q φ s (L * s) ∧ nm s (EE (ka θ) (mu θ) q φ) ≤ ENNReal.ofReal (L * s ^ 5) := by
  have μ0 : mu θ ≠ 0 := Complex.exp_ne_zero _
  have μi : ‖(mu θ)⁻¹‖ = 1 := by rw [norm_inv, mu_norm, inv_one]
  obtain ⟨q, φ, sym, odd, nrm, even, q0, cφ, cq, oE⟩ := start_base μ0 hκ hγ hd
  have cm : Cv (mm (ka θ) (mu θ) φ) := (cv_K _).mul ((cφ.rot μi).add (cφ.rot mu_norm))
  have cd : Cv (dm (mu θ) φ) := (cv_K _).mul ((cφ.rot μi).sub (cφ.rot mu_norm))
  have om := mm_ord (κ := ka θ) (μ := mu θ) nrm.o
  have od := dm_ord (μ := mu θ) nrm.o
  have cC : Cv (CC (mu θ) φ) := (cv_exp cos_coef).comp cd od
  have cS : Cv (SS (mu θ) φ) := (cv_exp sin_coef).comp cd od
  have cq1 : Cv (emb (dd q)) := by rw [emb_dd]; exact cq.dz
  have cq2 : Cv (emb (dd (dd q))) := by rw [emb_dd]; exact cq1.dz
  have cQ0 : Cv (QQ (ka θ) (mu θ) φ q) := cq.comp cm om
  have cQ1 : Cv (QQ (ka θ) (mu θ) φ (dd q)) := cq1.comp cm om
  have cQ2 : Cv (QQ (ka θ) (mu θ) φ (dd (dd q))) := cq2.comp cm om
  have ck : Cv (kk (ka θ)) := cv_K _
  have cl : Cv ll := cv_K _
  have ch : Cv (hh (ka θ) (mu θ) q φ) := Cv.rot (((((ck.mul ck).mul cQ2).mul cC)).add (((cl.mul cl).mul cQ0).mul cC)) mu_norm
  have ca := ((ck.mul cQ1).mul cC)
  have cb := ((cl.mul cQ0).mul cS)
  have cE : Cv (EE (ka θ) (mu θ) q φ) := ((ca.sub cb).rot mu_norm).add ((ca.add cb).rot μi)
  have ln1 : ‖mu θ * mu θ‖ = 1 := by rw [norm_mul, mu_norm, one_mul]
  have cW : Cv (Wr (mu θ * mu θ) (hh (ka θ) (mu θ) q φ) (dz φ) (dw φ)) :=
    ch.mul (((cv_K _).mul (cφ.dz.mul (cφ.dw.rot ln1))).sub ((cv_K _).mul ((cφ.dz.rot ln1).mul cφ.dw)))
  set h0 := cf (hh (ka θ) (mu θ) q φ) (0, 0) with hh0
  set w0 := cf (Wr (mu θ * mu θ) (hh (ka θ) (mu θ) q φ) (dz φ) (dw φ)) (0, 0) with hw0
  have m1 : mlt (ka θ) (mu θ * mu θ) q 1 = 0 := by
    have := E_deg1 (κ := ka θ) μ0 hκ (even 1 (by decide)) nrm (p := (1, 0)) rfl
    rw [oE (1, 0) (by simp), nrm.a] at this; simpa using this.symm
  have h00 : h0 ≠ 0 := fun h => by
    rw [hh0, h00_eq nrm.o, q0] at h
    rw [mlt, q0, h, zero_mul, add_zero] at m1
    have : (1 : ℂ) = 0 := by linear_combination 2 * h - m1
    exact one_ne_zero this
  have l0 : mu θ * mu θ ≠ 0 := mul_ne_zero μ0 μ0
  have w00 : w0 ≠ 0 := by
    have e : w0 = h0 * ((mu θ * mu θ)⁻¹ - mu θ * mu θ) := by
      have a : cf (dz φ) (0, 0) = 1 := by rw [dz, cf_ofCf]; simp [nrm.a]
      have b : cf (dw φ) (0, 0) = 1 := by rw [dw, cf_ofCf]; simp [nrm.b]
      rw [hw0, Wr, cf00_mul, cf_sub, cf_K_mul, cf_K_mul, cf00_mul, cf00_mul, cf_rot, cf_rot, a, b]; simp [hh0]
    rw [e]
    refine mul_ne_zero h00 fun h => dio_ne hγ hd 2 (by norm_num) ?_
    rw [zpow_two]
    calc _ = (mu θ * mu θ)⁻¹ * (mu θ * mu θ) := by rw [sub_eq_zero.mp h]
      _ = 1 := inv_mul_cancel₀ l0
  -- the auxiliary functions
  obtain ⟨vz, v0⟩ := vz_of_phi hθ sym odd nrm.a
  have v1 := v1_of_phi hθ sym nrm.a
  have cv := cv_vS cφ θ
  have oz : Ord 1 (zS φ θ) := zeta_ord (by rw [← mm_eq]; exact om)
  have cz : Cv (zS φ θ) := cv_zeta v0 v1 om oz vz cv cm
  have ce : Cv (eS φ θ) := by rw [← CC_eq _ _ nrm.o]; exact cC
  have near : ∀ F : DS, Ord 1 (F - K (cf F (0, 0))) := fun F p hp => by
    rw [show p = (0, 0) from Prod.ext (by simp only; omega) (by simp only; omega), cf_sub, cf_K, if_pos rfl, sub_self]
  have cdv : Cv (emb (dd (vS φ θ) - 1)) := by rw [map_sub, map_one, emb_dd]; exact cv.dz.sub cv_one
  have odv : Ord 1 (emb (dd (vS φ θ) - 1)) := emb_ord (by rw [map_sub, coeff_dd, zero_add, v1]; simp)
  have ofz : Ord 1 (dz φ - 1) := by
    have := near (dz φ); rwa [show cf (dz φ) (0, 0) = 1 by rw [dz, cf_ofCf]; simp [nrm.a], K_one] at this
  have hsv : HasSubst (vS φ θ) := HasSubst.of_constantCoeff_zero' (by simpa using v0)
  have csq : Cv (emb (PowerSeries.subst (vS φ θ) q)) := by rw [← comp_emb _ _ v0]; exact cq.comp cv (emb_ord v0)
  have osq : Ord 1 (emb (PowerSeries.subst (vS φ θ) q) - K 1) := by
    have := near (emb (PowerSeries.subst (vS φ θ) q))
    rwa [show cf (emb (PowerSeries.subst (vS φ θ) q)) (0, 0) = 1 by rw [← comp_emb _ _ v0, cf00_comp (emb_ord v0), q0]] at this
  obtain ⟨r, L, hr, hL, A⟩ := (cz.wz.and (ce.we.and ((cdv.evs odv).and ((cφ.evs nrm.o).and (((cφ.dz.sub cv_one).evs ofz).and
    (((csq.sub (cv_K 1)).evs osq).and (((ch.sub (cv_K h0)).evs (near _)).and ((cW.sub (cv_K w0)).evs (near _)))))))))
  obtain ⟨r', L', hr', hL', B⟩ := cE.low oE
  refine ⟨q, φ, h0, w0, min r r', max L L', q0, h00, w00, lt_min hr hr', le_max_of_le_left hL, fun s s0 hs => ⟨?_, ?_⟩⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := A s s0 (hs.trans (min_le_left _ _)) (max L L' * s)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) s0.le)
    have t0 : 0 ≤ max L L' * s := mul_nonneg (le_max_of_le_left hL) s0.le
    refine ⟨sym, odd, nrm.a, even, s0, t0, a1, a2, by rw [n1_emb]; exact a3, a4, a5, ?_, a7, a8, oE⟩
    rw [n1_emb]; exact (bnear a6 t0).trans (ENNReal.ofReal_le_ofReal (by rw [norm_one]))
  · exact (B s s0 (hs.trans (min_le_right _ _))).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right _ _))

end Treschev
