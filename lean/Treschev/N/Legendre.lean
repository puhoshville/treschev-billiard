import Treschev.N.Unique
import Treschev.N.Conv
/-! # Convergent inverse maps and the Legendre transform of a formal series

The Legendre transform passes from the support function of the boundary to the function whose graph is the boundary. -/
open Finset MvPowerSeries Filter Topology
open scoped ENNReal
namespace Treschev.N
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- b = X - W(b) has a solution, convergent if W is -/
theorem exists_inverse_fix (W : κ → Ser κ) (hW : ∀ i, Eqn 2 (W i) 0) :
    ∃ b : κ → Ser κ, (∀ i, constantCoeff (b i) = 0) ∧ (∀ i, b i = X i - subst b (W i)) ∧ ((∀ i, Cv (W i)) → ∀ i, Cv (b i)) := by
  have W0 : ∀ i, constantCoeff (W i) = 0 := fun i => by rw [((hW i).mono (by norm_num : 0 + 1 ≤ 2)).const, map_zero]
  let T : (κ → Ser κ) → κ → Ser κ := fun b i => X i - subst b (W i)
  have T0 : ∀ b : κ → Ser κ, (∀ i, constantCoeff (b i) = 0) → ∀ i, constantCoeff (T b i) = 0 := fun b hb i => by
    simp only [T]; rw [map_sub, constantCoeff_X, const_subst hb, W0, sub_zero]
  have contr : ∀ n (a b : κ → Ser κ), (∀ i, constantCoeff (a i) = 0) → (∀ i, constantCoeff (b i) = 0) → (∀ i, Eqn n (a i) (b i)) →
      ∀ i, Eqn (n + 1) (T a i) (T b i) := fun n a b ha hb h i => by
    rcases Nat.eq_zero_or_pos n with rfl | n1
    · exact eqn_one (by rw [T0 a ha, T0 b hb])
    · have := subst_lead n1 ha hb h (hW i)
      exact (Eqn.refl _ _).sub (this.mono (by omega))
  by_cases c : ∀ i, Cv (W i)
  · -- the ball ‖b‖ ≤ 2ρ is invariant for small ρ
    choose K hK hb using fun i => (c i).bd (hW i)
    have ev1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, nc (Pd (2 * ρ)) (W i) ≤ K i * ENNReal.ofReal (2 * ρ) ^ 2 := by
      have t : Tendsto (fun ρ : ℝ => 2 * ρ) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have : Tendsto (fun ρ : ℝ => 2 * ρ) (𝓝 0) (𝓝 (2 * 0)) := tendsto_id.const_mul 2
          rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ρ hρ using mul_pos two_pos (Set.mem_Ioi.mp hρ)
      exact t.eventually (eventually_all.mpr hb)
    have ev2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, K i * 4 * ENNReal.ofReal ρ ^ 1 ≤ 1 :=
      eventually_all.mpr fun i => lin_small (ENNReal.mul_ne_top (hK i) (by norm_num)) one_ne_zero one_ne_zero
    obtain ⟨ρ, ⟨h1, h2⟩, h3⟩ := ((ev1.and ev2).and self_mem_nhdsWithin).exists
    have ρ0 : (0 : ℝ) < ρ := h3
    obtain ⟨b, ⟨b0, bb⟩, fix⟩ := exists_fix T (fun b => (∀ i, constantCoeff (b i) = 0) ∧ ∀ i, nc (Pd ρ) (b i) ≤ ENNReal.ofReal (2 * ρ))
      ⟨fun i => map_zero _, fun i => by rw [Pi.zero_apply, nc_zero]; exact zero_le⟩
      (fun b hb => ⟨T0 b hb.1, fun i => by
        have hs := hasSubst_of_constantCoeff_zero hb.1
        have s := (Loc.sb hs).norm (P := Pd ρ) (Q := Pd (2 * ρ)) (B := 1) (fun N => by
          rw [sb_mono, one_mul]
          refine (nc_prod (isW_Pd ρ) _ _).trans ((prod_le_prod fun i _ => (nc_pow (isW_Pd ρ) _ _).trans (pow_le_pow_left (hb.2 i) _)).trans_eq ?_)
          rw [prod_pow_eq_pow_sum, Pd, Finsupp.degree_eq_sum]) (W i)
        rw [sb_apply, one_mul] at s
        refine (nc_sub _ _).trans ?_
        rw [nc_X]
        have e : ENNReal.ofReal (2 * ρ) = 2 * ENNReal.ofReal ρ := by rw [ENNReal.ofReal_mul two_pos.le]; norm_num
        calc ENNReal.ofReal ρ + nc (Pd ρ) (subst b (W i)) ≤ ENNReal.ofReal ρ + K i * ENNReal.ofReal (2 * ρ) ^ 2 := add_le_add le_rfl (s.trans (h1 i))
          _ = ENNReal.ofReal ρ + (K i * 4 * ENNReal.ofReal ρ ^ 1) * ENNReal.ofReal ρ := by rw [e]; ring
          _ ≤ ENNReal.ofReal ρ + 1 * ENNReal.ofReal ρ := add_le_add le_rfl (mul_le_mul' (h2 i) le_rfl)
          _ = _ := by rw [e]; ring⟩)
      (fun b h => ⟨fun i => by
          obtain ⟨d, hd, e⟩ := h 1
          rw [(e i).const (n := 0)]; exact hd.1 i,
        fun i => nc_limit fun k => by obtain ⟨d, hd, e⟩ := h k; exact ⟨d i, hd.2 i, e i⟩⟩)
      (fun n a b ha hb h => contr n a b ha.1 hb.1 h)
    exact ⟨b, b0, fun i => (congrFun fix i).symm, fun _ i => ⟨ρ, ρ0, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bb i)⟩⟩
  · obtain ⟨b, b0, fix⟩ := exists_fix T (fun b => ∀ i, constantCoeff (b i) = 0) (fun i => map_zero _) T0
      (fun b h i => by
          obtain ⟨d, hd, e⟩ := h 1
          rw [(e i).const (n := 0)]; exact hd i) contr
    exact ⟨b, b0, fun i => (congrFun fix i).symm, fun h => absurd h c⟩

/-- **Inverse of a map tangent to a diagonal one**, two-sided, convergent if the map is. -/
theorem exists_inverse (v : κ → Ser κ) (d : κ → ℂ) (d0 : ∀ i, d i ≠ 0) (hv : ∀ i, Eqn 2 (v i) (C (d i) * X i)) :
    ∃ b : κ → Ser κ, (∀ i, constantCoeff (b i) = 0) ∧ (∀ i, subst b (v i) = X i) ∧ (∀ i, subst v (b i) = X i) ∧
      ((∀ i, Cv (v i)) → ∀ i, Cv (b i)) := by
  -- right inverses for maps tangent to a diagonal one
  have right : ∀ (v : κ → Ser κ) (d : κ → ℂ), (∀ i, d i ≠ 0) → (∀ i, Eqn 2 (v i) (C (d i) * X i)) →
      ∃ b : κ → Ser κ, (∀ i, constantCoeff (b i) = 0) ∧ (∀ i, subst b (v i) = X i) ∧ (∀ i, Eqn 2 (b i) (C (d i)⁻¹ * X i)) ∧
        ((∀ i, Cv (v i)) → ∀ i, Cv (b i)) := fun v d d0 hv => by
    have cc : ∀ i, (C (d i)⁻¹ : Ser κ) * C (d i) = 1 := fun i => by rw [← map_mul, inv_mul_cancel₀ (d0 i), map_one]
    set W : κ → Ser κ := fun i => C (d i)⁻¹ * v i - X i
    have hW : ∀ i, Eqn 2 (W i) 0 := fun i => by
      have := ((Eqn.refl 2 (C (d i)⁻¹)).mul (hv i)).sub (Eqn.refl 2 (X i))
      rwa [← mul_assoc, cc, one_mul, sub_self] at this
    obtain ⟨b, b0, fix, cv⟩ := exists_inverse_fix W hW
    have hb := hasSubst_of_constantCoeff_zero b0
    have lin : ∀ i, Eqn 2 (b i) (X i) := fun i => by
      have := (hW i).subst_right b0
      rw [subst_zero' hb] at this
      have h := (Eqn.refl 2 (X i : Ser κ)).sub this
      rw [← fix, sub_zero] at h; exact h
    -- substitute d⁻¹ X
    set D1 : κ → Ser κ := fun i => C (d i)⁻¹ * X i
    have D0 : ∀ i, constantCoeff (D1 i) = 0 := fun i => by simp only [D1]; rw [map_mul, constantCoeff_X, mul_zero]
    have hD := hasSubst_of_constantCoeff_zero D0
    have vb : ∀ i, subst b (v i) = C (d i) * X i := fun i => by
      have e : v i = C (d i) * (W i + X i) := by simp only [W]; rw [sub_add_cancel, ← mul_assoc, mul_comm (C (d i)), cc, one_mul]
      rw [e, subst_mul hb, subst_C, subst_add hb, subst_X hb]
      linear_combination (C (d i) : Ser κ) * fix i
    refine ⟨fun i => subst D1 (b i), fun i => by rw [const_subst D0, b0], fun i => ?_, fun i => ?_, fun c i => ?_⟩
    · rw [← subst_comp_subst_apply hb hD, vb, subst_mul hD, subst_C, subst_X hD]
      simp only [D1]; rw [← mul_assoc, mul_comm (C (d i)), cc, one_mul]
    · have := (lin i).subst_right D0
      rwa [subst_X hD] at this
    · exact (cv (fun j => ((Cv.C _).mul (c j)).sub (Cv.X j)) i).subst (fun j => (Cv.C _).mul (Cv.X j)) D0
  have v0 : ∀ i, constantCoeff (v i) = 0 := fun i => by rw [(hv i).const (n := 1), map_mul, constantCoeff_X, mul_zero]
  have hsv := hasSubst_of_constantCoeff_zero v0
  obtain ⟨b, b0, hb, lb, cb⟩ := right v d d0 hv
  obtain ⟨c, c0, hc, -, -⟩ := right b (fun i => (d i)⁻¹) (fun i => inv_ne_zero (d0 i)) lb
  have hsb := hasSubst_of_constantCoeff_zero b0
  have hsc := hasSubst_of_constantCoeff_zero c0
  have e : c = v := funext fun i => by
    have := congrArg (subst c) (hb i)
    rw [subst_comp_subst_apply hsb hsc, subst_X hsc] at this
    simp only [hc] at this
    rw [← this]; exact congrFun subst_self (v i)
  exact ⟨b, b0, hb, fun i => by rw [← e]; exact hc i, cb⟩

/-- a two-sided inverse is unique -/
theorem inverse_unique {β : Type*} [Finite β] {v b b' : β → Ser β} (v0 : ∀ i, constantCoeff (v i) = 0) (b0' : ∀ i, constantCoeff (b' i) = 0)
    (h : ∀ i, subst v (b i) = X i) (h' : ∀ i, subst b' (v i) = X i) : b' = b := funext fun i => by
  have hv := hasSubst_of_constantCoeff_zero v0
  have hb := hasSubst_of_constantCoeff_zero b0'
  have := congrArg (subst b') (h i)
  rw [subst_comp_subst_apply hv hb, subst_X hb] at this
  simp only [h'] at this
  rw [← this]; exact congrFun subst_self (b i)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the coefficient of x_i² -/
noncomputable def q2 (G : Ser ι) (i : ι) : ℂ := coeff (Finsupp.single i 1 + Finsupp.single i 1) G

omit [Fintype ι] [DecidableEq ι] in
theorem degree_one {p : ι →₀ ℕ} (h : p.degree = 1) : ∃ i, p = Finsupp.single i 1 := by
  have p0 : p ≠ 0 := fun e => by rw [e] at h; simp at h
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp p0
  have hi : p i ≠ 0 := by simpa using hi
  have le : Finsupp.single i 1 ≤ p := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  obtain ⟨q, rfl⟩ := exists_add_of_le le
  have : q.degree = 0 := by rw [map_add, Finsupp.degree_single] at h; omega
  exact ⟨i, by rw [(Finsupp.degree_eq_zero_iff _).mp this, add_zero]⟩

theorem grad_lin {G : Ser ι} (hq : Sqr G) (i : ι) : Eqn 2 (D i G) (C (2 * q2 G i) * X i) := fun p hp => by
  rw [coeff_D, coeff_C_mul, coeff_X]
  by_cases h0 : p.degree = 0
  · rw [(Finsupp.degree_eq_zero_iff _).mp h0, zero_add, hq _ fun s hs => ?_, zero_mul, ite_eq_right, mul_zero]
    · intro h; have := DFunLike.congr_fun h i; simp at this
    · have := DFunLike.congr_fun hs i; simp at this; omega
  · obtain ⟨j, rfl⟩ := degree_one (p := p) (by omega)
    by_cases hj : j = i
    · subst hj; rw [ite_eq_left rfl, q2, Finsupp.single_eq_same]; push_cast; ring
    · rw [hq _ fun s hs => ?_, zero_mul, ite_eq_right, mul_zero]
      · intro h; have := DFunLike.congr_fun h i; simp [Finsupp.single_apply, hj] at this
      · have := DFunLike.congr_fun hs i; simp [Finsupp.single_apply, hj] at this; omega

/-- **The Legendre transform** K = (G - ∑ x_i ∂_iG) ∘ (∇G)⁻¹. It satisfies ∇K = -(∇G)⁻¹. -/
theorem legendre {G : Ser ι} (hq : Sqr G) (nz : ∀ i, q2 G i ≠ 0) : ∃ (ξ : ι → Ser ι) (K : Ser ι),
    (∀ i, constantCoeff (ξ i) = 0) ∧ (∀ i, subst ξ (D i G) = X i) ∧ (∀ i, subst (fun j => D j G) (ξ i) = X i) ∧
    K = subst ξ G - ∑ i, ξ i * X i ∧ (∀ i, D i K = -ξ i) ∧ Sqr K ∧ constantCoeff K = constantCoeff G ∧ (Cv G → Cv K) ∧ (cj G = G → cj K = K) := by
  have v0 : ∀ i, constantCoeff (D i G) = 0 := fun i => by rw [(grad_lin hq i).const (n := 1), map_mul, constantCoeff_X, mul_zero]
  obtain ⟨ξ, x0, h1, h2, cv⟩ := exists_inverse (fun i => D i G) (fun i => 2 * q2 G i) (fun i => mul_ne_zero two_ne_zero (nz i)) (grad_lin hq)
  have hx := hasSubst_of_constantCoeff_zero x0
  -- sums of convergent series
  have csum : ∀ (s : Finset ι) (f : ι → Ser ι), (∀ i, Cv (f i)) → Cv (∑ i ∈ s, f i) := fun s f hf => by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; have := Cv.C (β := ι) 0; rwa [map_zero] at this
    | insert a s ha ih => rw [sum_insert ha]; exact (hf a).add ih
  refine ⟨ξ, subst ξ G - ∑ i, ξ i * X i, x0, h1, h2, rfl, fun i => ?_, ?_, ?_, fun c => ?_, fun c => ?_⟩
  · rw [map_sub, chain hx, map_sum]
    simp only [h1, D_mul, D_X, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    rw [sum_congr rfl fun s _ => mul_comm (D i (ξ s)) (X s)]; ring
  · refine (sqr_iff _).mpr fun ε => ?_
    have e1 : ∀ i, (C (ev1 ε i) : Ser ι) * C (ev1 ε i) = 1 := fun i => by rw [← map_mul, ev1_sq, map_one]
    have gG := (sqr_iff G).mp hq ε
    -- ξ is odd in the same sense
    have c0 : ∀ i, constantCoeff (C (ev1 ε i) * rescale (ev1 ε) (ξ i)) = 0 := fun i => by rw [map_mul, const_rescale, x0, mul_zero]
    have hc := hasSubst_of_constantCoeff_zero c0
    have r0 : HasSubst fun i => rescale (ev1 ε) (ξ i) := hasSubst_of_constantCoeff_zero fun i => by rw [const_rescale, x0]
    have key : ∀ F : Ser ι, subst (fun i => C (ev1 ε i) * rescale (ev1 ε) (ξ i)) F = rescale (ev1 ε) (subst ξ (rescale (ev1 ε) F)) := fun F => by
      have hX : HasSubst (ev1 ε • (X : ι → Ser ι)) := HasSubst.smul_X _
      rw [rescale_subst _ hx r0, rescale_eq_subst (ev1 ε), subst_comp_subst_apply hX r0]
      congr 1; funext i; rw [Pi.smul_apply', smul_eq_C_mul, subst_mul r0, subst_C, subst_X r0]
    have eξ : (fun i => C (ev1 ε i) * rescale (ev1 ε) (ξ i)) = ξ := inverse_unique v0 c0 h2 fun i => by
      have dG : rescale (ev1 ε) (D i G) = C (ev1 ε i) * D i G := by
        have := D_rescale (ev1 ε) i G
        rw [gG] at this; nth_rewrite 2 [this]; rw [← mul_assoc, e1, one_mul]
      rw [key, dG, subst_mul hx, subst_C, h1, map_mul, resc_C, resc_X, ← mul_assoc, e1, one_mul]
    have gξ : ∀ i, rescale (ev1 ε) (ξ i) = C (ev1 ε i) * ξ i := fun i => by
      have h : C (ev1 ε i) * rescale (ev1 ε) (ξ i) = ξ i := congrFun eξ i
      linear_combination C (ev1 ε i) * h - rescale (ev1 ε) (ξ i) * e1 i
    have k := key G
    rw [eξ, gG] at k
    rw [map_sub, ← k, map_sum]; congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, gξ, resc_X]; linear_combination (ξ i * X i) * e1 i
  · rw [map_sub, const_subst x0, map_sum, sum_eq_zero fun i _ => by rw [map_mul, x0, zero_mul], sub_zero]
  · have cx := cv fun i => c.D i
    exact (c.subst cx x0).sub (csum _ _ fun i => (cx i).mul (Cv.X i))
  · have cx : (fun i => cj (ξ i)) = ξ := inverse_unique v0 (fun i => by rw [const_cj, x0, map_zero]) h2 fun i => by
      have := congrArg cj (h1 i)
      rwa [cj_subst hx, cj_D, c, cj_X] at this
    have cx' : ∀ i, cj (ξ i) = ξ i := fun i => congrFun cx i
    rw [map_sub, cj_subst hx, c, cx, map_sum]; congr 1
    exact sum_congr rfl fun i _ => by rw [map_mul, cx', cj_X]
end Treschev.N
#print axioms Treschev.N.legendre
