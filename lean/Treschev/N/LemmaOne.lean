import Treschev.N.Average
/-! # n dimensions: solving the averaged equation -/
open Finset Real MvPowerSeries
open scoped ENNReal
namespace Treschev.N
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ζ : ι → MvPowerSeries (ι ⊕ ι) ℂ} {e : MvPowerSeries (ι ⊕ ι) ℂ}

theorem sum_Iic {A : Type*} [AddCommMonoid A] (t : ι →₀ ℕ) (F : (ι →₀ ℕ) → A) :
    ∑ s ∈ Finset.Iic t, F s = F t + ∑ s ∈ Finset.Iio t, F s := by
  classical
  have : Finset.Iic t = insert t (Finset.Iio t) := by
    ext s; simp only [Finset.mem_Iic, mem_insert, Finset.mem_Iio]; exact le_iff_eq_or_lt
  rw [this, sum_insert (by simp)]

/-- forward substitution along the order of exponents -/
theorem exists_solve (M : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) (hd : ∀ t, M t t ≠ 0) (g : (ι →₀ ℕ) → ℂ) :
    ∃ f : (ι →₀ ℕ) → ℂ, ∀ t, ∑ s ∈ Finset.Iic t, M t s * f s = g t := by
  classical
  let F : (t : ι →₀ ℕ) → ((s : ι →₀ ℕ) → s < t → ℂ) → ℂ := fun t r =>
    (g t - ∑ s ∈ (Finset.Iio t).attach, M t s.1 * r s.1 (Finset.mem_Iio.mp s.2)) / M t t
  have wf : WellFounded ((· < ·) : (ι →₀ ℕ) → (ι →₀ ℕ) → Prop) := wellFounded_lt
  refine ⟨wf.fix F, fun t => ?_⟩
  rw [sum_Iic, wf.fix_eq F t]
  simp only [F]
  rw [mul_div_cancel₀ _ (hd t), Finset.sum_attach (Finset.Iio t) (fun s => M t s * wf.fix F s)]
  ring

theorem solve_unique (M : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) (hd : ∀ t, M t t ≠ 0) (f f' : (ι →₀ ℕ) → ℂ)
    (h : ∀ t, ∑ s ∈ Finset.Iic t, M t s * f s = ∑ s ∈ Finset.Iic t, M t s * f' s) : f = f' := by
  funext t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    have := h t
    rw [sum_Iic, sum_Iic,
      sum_congr rfl fun s hs => by rw [ih s (Finset.mem_Iio.mp hs)]] at this
    exact mul_left_cancel₀ (hd t) (add_right_cancel this)

/-- a column bound by 1/2 gives the solution bound with the same weights -/
theorem solve_bound (M : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) (p : (ι →₀ ℕ) → ℝ) (hp : ∀ t, 0 < p t) (hd : ∀ t, M t t = p t)
    (W : (ι →₀ ℕ) → ℝ≥0∞) (hW : ∀ t, W t ≠ ⊤)
    (hc : ∀ s, ∑' K, (if K = 0 then 0 else ‖M (s + K) s‖ₑ * (W (s + K) / ENNReal.ofReal (p (s + K)))) ≤ W s / 2)
    (f g : (ι →₀ ℕ) → ℂ) (hs : ∀ t, ∑ s ∈ Finset.Iic t, M t s * f s = g t) :
    ∑' t, ‖f t‖ₑ * W t ≤ 2 * ∑' t, ‖g t‖ₑ * (W t / ENNReal.ofReal (p t)) := by
  classical
  have row : ∀ t, ‖f t‖ₑ * W t ≤ ‖g t‖ₑ * (W t / ENNReal.ofReal (p t)) +
      ∑ s ∈ Finset.Iio t, ‖M t s‖ₑ * (W t / ENNReal.ofReal (p t)) * ‖f s‖ₑ := fun t => by
    have h := hs t
    rw [sum_Iic, hd] at h
    have h2 : (p t : ℂ) * f t = g t - ∑ s ∈ Finset.Iio t, M t s * f s := by rw [← h]; ring
    have h3 : ENNReal.ofReal (p t) * ‖f t‖ₑ ≤ ‖g t‖ₑ + ∑ s ∈ Finset.Iio t, ‖M t s‖ₑ * ‖f s‖ₑ := by
      calc _ = ‖(p t : ℂ) * f t‖ₑ := by
            rw [eNorm_mul]; congr 1; rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hp t).le]
        _ ≤ ‖g t‖ₑ + ‖∑ s ∈ Finset.Iio t, M t s * f s‖ₑ := by rw [h2]; exact eNorm_sub_le
        _ ≤ _ := by
            gcongr; exact (eNorm_sum_le _ _).trans (sum_le_sum fun s _ => (eNorm_mul _ _).le)
    have p0 : ENNReal.ofReal (p t) ≠ 0 := by simpa using hp t
    have pt : ENNReal.ofReal (p t) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc _ = (ENNReal.ofReal (p t) * ‖f t‖ₑ) * (W t / ENNReal.ofReal (p t)) := by
          rw [mul_right_comm, ENNReal.mul_div_cancel p0 pt, mul_comm]
      _ ≤ (‖g t‖ₑ + ∑ s ∈ Finset.Iio t, ‖M t s‖ₑ * ‖f s‖ₑ) * (W t / ENNReal.ofReal (p t)) := by gcongr
      _ = _ := by rw [add_mul, sum_mul]; congr 1; exact sum_congr rfl fun s _ => by ring
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  obtain ⟨T, hT⟩ : ∃ T : ι →₀ ℕ, S ⊆ Finset.Iic T := ⟨S.sup id, fun s hs => Finset.mem_Iic.mpr (Finset.le_sup (f := id) hs)⟩
  refine (sum_le_sum_of_subset hT).trans ?_
  set A := ∑ t ∈ Finset.Iic T, ‖f t‖ₑ * W t
  have Afin : A ≠ ⊤ := ENNReal.sum_ne_top.mpr fun t _ => ENNReal.mul_ne_top enorm_ne_top (hW t)
  set G := ∑' t, ‖g t‖ₑ * (W t / ENNReal.ofReal (p t))
  have B : ∑ t ∈ Finset.Iic T, ∑ s ∈ Finset.Iio t, ‖M t s‖ₑ * (W t / ENNReal.ofReal (p t)) * ‖f s‖ₑ ≤ A / 2 := by
    calc _ = ∑ s ∈ Finset.Iic T, ∑ t ∈ (Finset.Iic T).filter (s < ·), ‖M t s‖ₑ * (W t / ENNReal.ofReal (p t)) * ‖f s‖ₑ := by
          refine sum_comm' fun t s => ?_
          simp only [Finset.mem_Iic, Finset.mem_Iio, mem_filter]
          exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.2.le.trans h.1⟩, fun h => h.1⟩
      _ ≤ ∑ s ∈ Finset.Iic T, W s / 2 * ‖f s‖ₑ := by
          refine sum_le_sum fun s _ => ?_
          rw [← sum_mul]; gcongr
          refine le_trans ?_ (hc s)
          calc _ = ∑ K ∈ ((Finset.Iic T).filter (s < ·)).image (· - s), (if K = 0 then 0 else ‖M (s + K) s‖ₑ * (W (s + K) / ENNReal.ofReal (p (s + K)))) := by
                rw [sum_image]
                · refine sum_congr rfl fun t ht => ?_
                  have lt := (mem_filter.mp ht).2
                  have : t - s ≠ 0 := fun h0 => lt.not_ge (tsub_eq_zero_iff_le.mp h0)
                  simp only [this, ite_false, add_tsub_cancel_of_le lt.le]
                · intro x hx y hy hxy
                  have hx' := (mem_filter.mp hx).2.le
                  have hy' := (mem_filter.mp hy).2.le
                  rw [← add_tsub_cancel_of_le hx', ← add_tsub_cancel_of_le hy']; exact congrArg (s + ·) hxy
            _ ≤ _ := ENNReal.sum_le_tsum _
      _ = A / 2 := by
          simp only [A, div_eq_mul_inv, sum_mul]; exact sum_congr rfl fun s _ => by ring
  have C : A ≤ G + A / 2 := by
    calc A ≤ ∑ t ∈ Finset.Iic T, (‖g t‖ₑ * (W t / ENNReal.ofReal (p t)) + ∑ s ∈ Finset.Iio t, ‖M t s‖ₑ * (W t / ENNReal.ofReal (p t)) * ‖f s‖ₑ) :=
          sum_le_sum fun t _ => row t
      _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add (ENNReal.sum_le_tsum _) B
  have D : A / 2 ≤ G := by
    have h2 : A / 2 ≠ ⊤ := ENNReal.div_ne_top Afin two_ne_zero
    have : A / 2 + A / 2 ≤ G + A / 2 := by rw [ENNReal.add_halves]; exact C
    exact (ENNReal.add_le_add_iff_right h2).mp this
  calc A = 2 * (A / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ _ := by gcongr

/-- the weight of c^t on the ball |z|²=|w|² ≤ ρ² -/
noncomputable def ball (ρ : ℝ) (t : ι →₀ ℕ) : ℝ := w t * ρ ^ (2 * deg t)

/-- **Lemma 1 in n dimensions.** ζ is the adapted coordinate, e the weight, `small ζ e ρ` a weighted norm of
ζ - (z+w)/2 and e - 1 on the ball of radius ρ. If it is small, then for every g the equation
⟨∑ f_s ζ^{2s} e⟩ = ∑ g_t c^t has exactly one formal solution f, and
∑ |f_t| ball(t) ≤ 2 ∑ |g_t| ball(t) / p_t, with the SAME radius ρ. -/
theorem lemma_one [Nonempty ι] (h : Adapted ζ e) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hs : ENNReal.ofReal (2 * 9 ^ Fintype.card ι) * (small ζ e ρ * (1 - small ζ e ρ)⁻¹) ≤ 1 / 2) (g : (ι →₀ ℕ) → ℂ) :
    (∃! f : (ι →₀ ℕ) → ℂ, ∀ t, ∑ s ∈ Finset.Iic t, P ζ e t s * f s = g t) ∧
    ∀ f : (ι →₀ ℕ) → ℂ, (∀ t, ∑ s ∈ Finset.Iic t, P ζ e t s * f s = g t) →
      ∑' t, ‖f t‖ₑ * ENNReal.ofReal (ball ρ t) ≤ 2 * ∑' t, ‖g t‖ₑ * (ENNReal.ofReal (ball ρ t) / ENNReal.ofReal (pp t)) := by
  have hd : ∀ t, P ζ e t t ≠ 0 := fun t => by rw [P_diag h]; exact_mod_cast (pp_pos t).ne'
  refine ⟨?_, fun f hf => solve_bound (P ζ e) pp pp_pos (P_diag h) (fun t => ENNReal.ofReal (ball ρ t)) (fun _ => ENNReal.ofReal_ne_top) (fun s => ?_) f g hf⟩
  · obtain ⟨f, hf⟩ := exists_solve (P ζ e) hd g
    exact ⟨f, hf, fun f' hf' => solve_unique _ hd _ _ fun t => by rw [hf', hf]⟩
  · refine le_trans (le_of_eq (tsum_congr fun K => ?_)) ((column h hρ s).trans ?_)
    · split_ifs
      · rfl
      · rw [ENNReal.ofReal_div_of_pos (pp_pos _)]; rfl
    · refine (mul_le_mul_left hs _).trans (le_of_eq ?_)
      rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm]; rfl

/-! The hypotheses are satisfiable: the unperturbed coordinate ζ = (z+w)/2, e = 1. -/
noncomputable def model (l : ι) : MvPowerSeries (ι ⊕ ι) ℂ := C (1 / 2 : ℂ) * (X (Sum.inl l) + X (Sum.inr l))

theorem jk_inj {p q : (ι →₀ ℕ) × (ι →₀ ℕ)} : jk p = jk q ↔ p = q :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.symm.injective.eq_iff
theorem jk_inl (l : ι) : jk (Finsupp.single l 1, 0) = Finsupp.single (Sum.inl l) 1 := by
  ext i; rcases i with i | i <;> simp [jk, Finsupp.single_apply]
theorem jk_inr (l : ι) : jk (0, Finsupp.single l 1) = Finsupp.single (Sum.inr l) 1 := by
  ext i; rcases i with i | i <;> simp [jk, Finsupp.single_apply]
theorem jk_zero : jk ((0, 0) : (ι →₀ ℕ) × (ι →₀ ℕ)) = 0 := by
  ext i; rcases i with i | i <;> simp [jk]

theorem coeff_model (l : ι) (p : (ι →₀ ℕ) × (ι →₀ ℕ)) : coeff (jk p) (model l) =
    1 / 2 * ((if p = (Finsupp.single l 1, 0) then 1 else 0) + if p = (0, Finsupp.single l 1) then 1 else 0) := by
  rw [model, coeff_C_mul, map_add, coeff_X, coeff_X, ← jk_inl, ← jk_inr]; simp only [jk_inj]
theorem coeff_one' (p : (ι →₀ ℕ) × (ι →₀ ℕ)) : coeff (jk p) (1 : MvPowerSeries (ι ⊕ ι) ℂ) = if p = (0, 0) then 1 else 0 := by
  rw [coeff_one, ← jk_zero]; simp only [jk_inj]

theorem model_zero (l : ι) (N : ι →₀ ℕ) (h : N ≠ Finsupp.single l 1) (p) (hp : p ∈ antidiagonal N) : coeff (jk p) (model l) = 0 := by
  have hp := HasAntidiagonal.mem_antidiagonal.mp hp
  rw [coeff_model, ite_eq_right, ite_eq_right]
  · simp
  · rintro rfl; exact h (by simpa using hp.symm)
  · rintro rfl; exact h (by simpa using hp.symm)
theorem one_zero (N : ι →₀ ℕ) (h : N ≠ 0) (p) (hp : p ∈ antidiagonal N) : coeff (jk p) (1 : MvPowerSeries (ι ⊕ ι) ℂ) = 0 := by
  have hp := HasAntidiagonal.mem_antidiagonal.mp hp
  rw [coeff_one', ite_eq_right]
  rintro rfl; exact h (by simpa using hp.symm)

theorem model_adapted : Adapted (model (ι := ι)) 1 where
  z_sym l p := by
    obtain ⟨a, b⟩ := p
    simp only [coeff_model, Prod.swap_prod_mk, Prod.mk.injEq, and_comm (a := b = _)]; rw [add_comm]
  z_par l N h := model_zero l N fun e => h 0 (by simpa using e)
  z_diag l N := by
    simp only [coeff_model, ← mul_sum, sum_add_distrib, sum_ite_eq', HasAntidiagonal.mem_antidiagonal, add_zero, zero_add]
    by_cases h : Finsupp.single l 1 = N
    · simp only [h, ite_true]; norm_num
    · simp [h, Ne.symm h]
  e_sym p := by
    obtain ⟨a, b⟩ := p
    simp only [coeff_one', Prod.swap_prod_mk, Prod.mk.injEq, and_comm (a := b = _)]
  e_par N h := one_zero N fun e => h 0 (by simpa using e)
  e_diag N := by
    simp only [coeff_one', sum_ite_eq', HasAntidiagonal.mem_antidiagonal, add_zero, eq_comm (a := (0 : ι →₀ ℕ))]

theorem model_small (ρ : ℝ) : small (model (ι := ι)) 1 ρ = 0 := by
  have D : ∀ κ : ι →₀ ℕ, Dser (sz (model (ι := ι)) 1) κ = 0 := fun κ => by
    by_cases h : κ = 0
    · subst h; simp [Dser, deg, coeff_apply]
    · have : sz (model (ι := ι)) 1 κ = 0 := by
        rw [sz, sum_eq_zero fun l _ => sum_eq_zero fun p hp => ?_, sum_eq_zero fun p hp => ?_]
        · simp
        · rw [one_zero (2 • κ) (by simpa using h) p hp, norm_zero]
        · rw [model_zero l _ (by simpa using h) p hp, norm_zero]
      simp [Dser, this, coeff_apply]
  rw [small, Nw]
  exact ENNReal.tsum_eq_zero.mpr fun K => by simp [coeff_apply, D K]

end Treschev.N
#print axioms Treschev.N.lemma_one
#print axioms Treschev.N.model_small
