import Treschev.Wiener
set_option linter.deprecated false

/-! Order of vanishing, symmetry and parity of double series. -/
open Finset PowerSeries
namespace Treschev

/-- All coefficients of total degree < K vanish. -/
def Ord (K : ℕ) (F : DS) : Prop := ∀ p : ℕ × ℕ, p.1 + p.2 < K → cf F p = 0
def Sym (F : DS) : Prop := ∀ p : ℕ × ℕ, cf F p.swap = cf F p
def OddS (F : DS) : Prop := ∀ p : ℕ × ℕ, Even (p.1 + p.2) → cf F p = 0
def EvenS (F : DS) : Prop := ∀ p : ℕ × ℕ, Odd (p.1 + p.2) → cf F p = 0

@[simp] theorem cf_add (F G : DS) (p) : cf (F + G) p = cf F p + cf G p := by simp [cf]
@[simp] theorem cf_sub (F G : DS) (p) : cf (F - G) p = cf F p - cf G p := by simp [cf]
@[simp] theorem cf_zero (p) : cf 0 p = 0 := by simp [cf]
theorem cf_sum {ι} (s : Finset ι) (F : ι → DS) (p) : cf (∑ i ∈ s, F i) p = ∑ i ∈ s, cf (F i) p := by simp [cf]
/-- series from its coefficients -/
noncomputable def ofCf (c : ℕ × ℕ → ℂ) : DS := fun n => c (n 0, n 1)
@[simp] theorem cf_ofCf (c) (p) : cf (ofCf c) p = c p := by
  rw [cf, MvPowerSeries.coeff_apply, ofCf, ix_0, ix_1]

theorem Ord.mul {K L : ℕ} {F G : DS} (hF : Ord K F) (hG : Ord L G) : Ord (K + L) (F * G) := fun p hp => by
  rw [cf_mul]
  refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at ha hb
  by_cases h : a.1 + b.1 < K
  · rw [hF (a.1, b.1) h, zero_mul]
  · rw [hG (a.2, b.2) (by simp only; omega), mul_zero]
theorem Ord.mono {K L : ℕ} {F : DS} (h : Ord L F) (hk : K ≤ L) : Ord K F := fun p hp => h p (by omega)
theorem Ord.zero (F : DS) : Ord 0 F := fun p hp => by omega
theorem Ord.add {K} {F G : DS} (hF : Ord K F) (hG : Ord K G) : Ord K (F + G) := fun p hp => by
  simp [hF p hp, hG p hp]
theorem Ord.sub {K} {F G : DS} (hF : Ord K F) (hG : Ord K G) : Ord K (F - G) := fun p hp => by
  simp [hF p hp, hG p hp]
theorem Ord.sum {ι} {K} (s : Finset ι) (F : ι → DS) (h : ∀ i ∈ s, Ord K (F i)) : Ord K (∑ i ∈ s, F i) :=
  fun p hp => by rw [cf_sum]; exact sum_eq_zero fun i hi => h i hi p hp
theorem Ord.pow {F : DS} (h : Ord 1 F) (n : ℕ) : Ord n (F ^ n) := by
  induction n with
  | zero => exact Ord.zero _
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Ord.pow_sub {K : ℕ} {F G : DS} (hF : Ord 1 F) (hG : Ord 1 G) (h : Ord K (F - G)) (n : ℕ) :
    Ord (K + n) (F ^ (n + 1) - G ^ (n + 1)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have : F ^ (n + 1 + 1) - G ^ (n + 1 + 1) = (F ^ (n + 1) - G ^ (n + 1)) * F + G ^ (n + 1) * (F - G) := by ring
    rw [this]
    exact ((ih.mul hF).mono (by omega)).add (((hG.pow (n + 1)).mul h).mono (by omega))

theorem EvenS.mul_odd {F G : DS} (hF : EvenS F) (hG : OddS G) : OddS (F * G) := fun p hp => by
  rw [cf_mul]
  refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at ha hb
  rcases Nat.even_or_odd (a.1 + b.1) with h | h
  · rw [hG (a.2, b.2) (by
      have : (a.1 + b.1) + (a.2 + b.2) = p.1 + p.2 := by omega
      rw [← this] at hp; exact (Nat.even_add.mp hp).mp h), mul_zero]
  · rw [hF (a.1, b.1) h, zero_mul]

/-- Restriction to the diagonal z=w=T. -/
theorem coeff_diag (F : DS) (N : ℕ) : PowerSeries.coeff N (Phi 1 1 F) = ∑ p ∈ antidiagonal N, cf F p := by
  simp [Phi]

theorem diag_ord {K : ℕ} {F : DS} (h : Ord K F) (N : ℕ) (hN : N < K) : PowerSeries.coeff N (Phi 1 1 F) = 0 := by
  rw [coeff_diag]; exact sum_eq_zero fun p hp => h p (by rw [HasAntidiagonal.mem_antidiagonal.mp hp]; exact hN)

end Treschev
