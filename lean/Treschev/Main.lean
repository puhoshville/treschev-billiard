import Treschev.Lemma1
import Treschev.Triangular
import Treschev.FromPhi
set_option linter.deprecated false

/-! # Lemma 1, assembled -/
open Finset PowerSeries
open scoped ENNReal
namespace Treschev

variable {ζ e : DS} {ρ ε : ℝ}

theorem column_half (h : Adapted ζ e ρ ε) (hε : 400 * ε ≤ 1) (n K : ℕ) :
    ∑ k ∈ range K, ‖(ρ : ℂ) ^ (2 * k) * P ζ e (n + k) n - (if k = 0 then (p n : ℂ) else 0)‖ / p (n + k)
      ≤ 1 / 2 := by
  have e0 := h.eps_nonneg
  have pn := p_pos n
  set x : ℕ → ℂ := fun k => (ρ : ℂ) ^ (2 * k) * P ζ e (n + k) n - (if k = 0 then (p n : ℂ) else 0)
  have c := (ENNReal.sum_le_tsum (range K)).trans (columns h (by linarith) n)
  have c2 : ENNReal.ofReal (∑ k ∈ range K, √(1 + 4 * (k : ℝ)) * ‖x k‖) ≤ ENNReal.ofReal (200 * ε * p n) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
    refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) c
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm]
  have c3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp c2
  have c4 : ∑ k ∈ range K, ‖x k‖ / p (n + k) ≤ (∑ k ∈ range K, √(1 + 4 * (k : ℝ)) * ‖x k‖) / p n := by
    rw [sum_div]
    refine sum_le_sum fun k _ => ?_
    rw [div_le_div_iff₀ (p_pos _) pn]
    nlinarith [mul_le_mul_of_nonneg_left (p_ratio n k) (norm_nonneg (x k))]
  refine c4.trans ((div_le_iff₀ pn).mpr (c3.trans ?_))
  nlinarith

theorem P_diag_ne (h : Adapted ζ e ρ ε) (hε : 400 * ε ≤ 1) (n : ℕ) : P ζ e n n ≠ 0 := by
  intro h0
  have := column_half h hε n 1
  simp [h0, abs_of_pos (p_pos n), (p_pos n).ne'] at this
  norm_num at this

/-- **Lemma 1.** Let ζ be the adapted coordinate and e = cos d, ε ≤ 1/400. For every right-hand side g
the equation ⟨f(ζ)·cos d⟩ = g, f = Σ f_n ζ^{2n}, has exactly one formal solution, and
Σ_{n<J} |f_n| ρ^{2n} ≤ 2 Σ_{n<J} |g_n| ρ^{2n} / p_n for all J, with the SAME radius ρ. -/
theorem lemma_one (h : Adapted ζ e ρ ε) (hε : 400 * ε ≤ 1) (g : ℕ → ℂ) :
    ∃! f : ℕ → ℂ, (∀ j, ∑ n ∈ range (j + 1), P ζ e j n * f n = g j) ∧
      ∀ J, ∑ n ∈ range J, ‖f n‖ * ρ ^ (2 * n) ≤ 2 * ∑ n ∈ range J, ‖g n‖ * ρ ^ (2 * n) / p n := by
  have hd := P_diag_ne h hε
  have s := solve_spec (P ζ e) hd g
  refine ⟨solve (P ζ e) g, ⟨s, triangular_bound _ p p_pos ρ h.rho_pos (column_half h hε) _ g s⟩, ?_⟩
  rintro f ⟨hf, -⟩
  exact solve_unique _ hd _ _ fun j => by rw [hf, s]

/-! ### Everything from φ -/

/-- m/(2cos(θ/2)) and d in shifted coordinates; c j k = cos((j-k)θ/2), s j k = sin((j-k)θ/2). -/
noncomputable def mS (φ : DS) (θ : ℝ) : DS :=
  ofCf fun p => cf φ p * (Real.cos (((p.1 : ℝ) - p.2) * (θ / 2)) : ℝ) / (2 * (Real.cos (θ / 2) : ℝ))
noncomputable def dS (φ : DS) (θ : ℝ) : DS :=
  ofCf fun p => cf φ p * (-Complex.I * (Real.sin (((p.1 : ℝ) - p.2) * (θ / 2)) : ℝ))
noncomputable def zS (φ : DS) (θ : ℝ) : DS :=
  zeta (mS φ θ) fun N => ∑ p ∈ antidiagonal N, cf (mS φ θ) p
noncomputable def eS (φ : DS) (θ : ℝ) : DS := cosS (dS φ θ)

/-- All structural hypotheses of Lemma 1 follow from the symmetries of φ = z + w + O₃;
only the smallness of ζ-(z+w)/2 and cos d - 1 is left as an assumption. -/
theorem adapted_of_phi (φ : DS) (θ : ℝ) (hθ : Real.cos (θ / 2) ≠ 0) (hs : Sym φ) (ho : OddS φ)
    (h10 : cf φ (1, 0) = 1) (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (z1 : ∑' N : ℕ, ∑ p ∈ antidiagonal (N + 2), ‖cf (zS φ θ) p‖ₑ * ENNReal.ofReal (ρ ^ (N + 1) * ((N : ℝ) + 3) ^ 3)
      ≤ ENNReal.ofReal ε)
    (e1 : ∑' N : ℕ, ∑ p ∈ antidiagonal (N + 1), ‖cf (eS φ θ) p‖ₑ * ENNReal.ofReal (ρ ^ (N + 1) * ((N : ℝ) + 2) ^ 3)
      ≤ ENNReal.ofReal ε) : Adapted (zS φ θ) (eS φ θ) ρ ε := by
  have msym : Sym (mS φ θ) := fun p => by
    simp only [mS, cf_ofCf, hs p, Prod.fst_swap, Prod.snd_swap]
    rw [show ((p.2 : ℝ) - p.1) * (θ / 2) = -(((p.1 : ℝ) - p.2) * (θ / 2)) by ring, Real.cos_neg]
  have modd : OddS (mS φ θ) := fun p hp => by simp [mS, ho p hp]
  have mord : Ord 1 (mS φ θ) := fun p hp => modd p (by rw [show p.1 + p.2 = 0 by omega]; simp)
  have dasym : Asym (dS φ θ) := fun p => by
    simp only [dS, cf_ofCf, hs p, Prod.fst_swap, Prod.snd_swap]
    rw [show ((p.2 : ℝ) - p.1) * (θ / 2) = -(((p.1 : ℝ) - p.2) * (θ / 2)) by ring, Real.sin_neg]
    push_cast; ring
  have dodd : OddS (dS φ θ) := fun p hp => by simp [dS, ho p hp]
  have h01 : cf φ (0, 1) = 1 := by rw [← h10]; exact hs (1, 0)
  have c0 : ((Real.cos (θ / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hθ
  have m1 : ∑ p ∈ antidiagonal 1, cf (mS φ θ) p = 1 := by
    have : antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} := by decide
    rw [this, sum_pair (by decide)]
    simp only [mS, cf_ofCf, h10, h01]
    rw [show (((0 : ℕ) : ℝ) - (1 : ℕ)) * (θ / 2) = -(θ / 2) by push_cast; ring, Real.cos_neg,
      show (((1 : ℕ) : ℝ) - (0 : ℕ)) * (θ / 2) = θ / 2 by push_cast; ring]
    field_simp; norm_num
  have ueven : ∀ N, Even N → ∑ p ∈ antidiagonal N, cf (mS φ θ) p = 0 := fun N hN =>
    sum_eq_zero fun p hp => modd p (by rw [HasAntidiagonal.mem_antidiagonal.mp hp]; exact hN)
  exact ⟨hρ, hε, zeta_symm msym, zeta_odd modd ueven, zeta_diag mord m1 (fun _ => rfl), cosS_symm dasym,
    cosS_even dodd, cosS_diag dasym, z1, e1⟩

end Treschev
