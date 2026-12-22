import Treschev.Wiener
set_option linter.deprecated false

/-! Construction of ζ = v⁻¹(m) and e = cos d from φ, as formal series, and their symmetries. -/
open Finset PowerSeries
namespace Treschev

/-- All coefficients of total degree < K vanish. -/
def Ord (K : ℕ) (F : DS) : Prop := ∀ p : ℕ × ℕ, p.1 + p.2 < K → cf F p = 0
def Sym (F : DS) : Prop := ∀ p : ℕ × ℕ, cf F p.swap = cf F p
def Asym (F : DS) : Prop := ∀ p : ℕ × ℕ, cf F p.swap = -cf F p
def OddS (F : DS) : Prop := ∀ p : ℕ × ℕ, Even (p.1 + p.2) → cf F p = 0
def EvenS (F : DS) : Prop := ∀ p : ℕ × ℕ, Odd (p.1 + p.2) → cf F p = 0

@[simp] theorem cf_add (F G : DS) (p) : cf (F + G) p = cf F p + cf G p := by simp [cf]
@[simp] theorem cf_sub (F G : DS) (p) : cf (F - G) p = cf F p - cf G p := by simp [cf]
@[simp] theorem cf_zero (p) : cf 0 p = 0 := by simp [cf]
theorem cf_sum {ι} (s : Finset ι) (F : ι → DS) (p) : cf (∑ i ∈ s, F i) p = ∑ i ∈ s, cf (F i) p := by simp [cf]
/-- scalar multiplication -/
noncomputable def sc (a : ℂ) (F : DS) : DS := PowerSeries.C (PowerSeries.C a) * F
@[simp] theorem cf_sc (a : ℂ) (F : DS) (p) : cf (sc a F) p = a * cf F p := by
  simp [sc, cf, PowerSeries.coeff_C_mul]
theorem cf_one (p : ℕ × ℕ) : cf 1 p = if p = (0, 0) then 1 else 0 := by
  rcases p with ⟨a, b⟩
  by_cases h : a = 0 <;> by_cases h' : b = 0 <;> simp [cf, PowerSeries.coeff_one, h, h']
/-- series from its coefficients -/
noncomputable def ofCf (c : ℕ × ℕ → ℂ) : DS := PowerSeries.mk fun j => PowerSeries.mk fun k => c (j, k)
@[simp] theorem cf_ofCf (c) (p) : cf (ofCf c) p = c p := by simp [cf, ofCf]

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
theorem Ord.sc {K} {F : DS} (hF : Ord K F) (a : ℂ) : Ord K (sc a F) := fun p hp => by simp [hF p hp]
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

theorem Sym.mul {F G : DS} (hF : Sym F) (hG : Sym G) : Sym (F * G) := fun p => by
  rw [cf_mul, cf_mul, Prod.fst_swap, Prod.snd_swap, sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    rw [← hF (a.1, b.1), ← hG (a.2, b.2)]; rfl
theorem Asym.mul {F G : DS} (hF : Asym F) (hG : Asym G) : Sym (F * G) := fun p => by
  rw [cf_mul, cf_mul, Prod.fst_swap, Prod.snd_swap, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have h1 := hF (a.1, b.1); have h2 := hG (a.2, b.2)
  simp only [Prod.swap_prod_mk] at h1 h2
  rw [h1, h2]; ring
theorem Sym.one : Sym 1 := fun p => by
  rcases p with ⟨a, b⟩; rw [cf_one, cf_one]; simp only [Prod.swap_prod_mk, Prod.mk.injEq]; simp only [and_comm]
theorem Sym.pow {F : DS} (h : Sym F) (n : ℕ) : Sym (F ^ n) := by
  induction n with
  | zero => simpa using Sym.one
  | succ n ih => rw [pow_succ]; exact ih.mul h
theorem EvenS.one : EvenS 1 := fun p hp => by
  rw [cf_one, if_neg]; rintro rfl; simp at hp
theorem OddS.mul {F G : DS} (hF : OddS F) (hG : OddS G) : EvenS (F * G) := fun p hp => by
  rw [cf_mul]
  refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at ha hb
  rcases Nat.even_or_odd (a.1 + b.1) with h | h
  · rw [hF (a.1, b.1) h, zero_mul]
  · rw [hG (a.2, b.2) (by
      have : (a.1 + b.1) + (a.2 + b.2) = p.1 + p.2 := by omega
      rw [← this] at hp; exact (Nat.odd_add.mp hp).mp h), mul_zero]
theorem EvenS.mul_odd {F G : DS} (hF : EvenS F) (hG : OddS G) : OddS (F * G) := fun p hp => by
  rw [cf_mul]
  refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at ha hb
  rcases Nat.even_or_odd (a.1 + b.1) with h | h
  · rw [hG (a.2, b.2) (by
      have : (a.1 + b.1) + (a.2 + b.2) = p.1 + p.2 := by omega
      rw [← this] at hp; exact (Nat.even_add.mp hp).mp h), mul_zero]
  · rw [hF (a.1, b.1) h, zero_mul]
theorem OddS.pow {F : DS} (h : OddS F) (n : ℕ) : EvenS (F ^ (2 * n)) ∧ OddS (F ^ (2 * n + 1)) := by
  induction n with
  | zero => exact ⟨by simpa using EvenS.one, by simpa using h⟩
  | succ n ih =>
    have e : EvenS (F ^ (2 * (n + 1))) := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pow_succ]; exact ih.2.mul h
    exact ⟨e, by rw [pow_succ]; exact e.mul_odd h⟩

/-! ### Inversion of v -/

/-- Approximations to the solution of ζ = m - Σ_{N≥2} u_N ζ^N. -/
noncomputable def ap (m : DS) (u : ℕ → ℂ) : ℕ → DS
  | 0 => 0
  | D + 1 => m - ∑ N ∈ range D, sc (u (N + 2)) (ap m u D ^ (N + 2))

variable {m : DS} {u : ℕ → ℂ}

theorem ap_ord (hm : Ord 1 m) (D : ℕ) : Ord 1 (ap m u D) := by
  induction D with
  | zero => intro p _; simp [ap]
  | succ D ih =>
    exact hm.sub (Ord.sum _ _ fun N _ => ((ih.pow (N + 2)).mono (by omega)).sc _)

theorem ap_step (hm : Ord 1 m) (D : ℕ) : Ord (D + 1) (ap m u (D + 1) - ap m u D) := by
  induction D with
  | zero => simpa [ap] using hm
  | succ D ih =>
    have : ap m u (D + 1 + 1) - ap m u (D + 1) =
        ∑ N ∈ range D, sc (u (N + 2)) (ap m u D ^ (N + 2) - ap m u (D + 1) ^ (N + 2)) -
          sc (u (D + 2)) (ap m u (D + 1) ^ (D + 2)) := by
      have h1 : ap m u (D + 1 + 1) = m - ∑ N ∈ range (D + 1), sc (u (N + 2)) (ap m u (D + 1) ^ (N + 2)) := rfl
      have h2 : ap m u (D + 1) = m - ∑ N ∈ range D, sc (u (N + 2)) (ap m u D ^ (N + 2)) := rfl
      have h3 : ∑ N ∈ range D, sc (u (N + 2)) (ap m u D ^ (N + 2)) = m - ap m u (D + 1) := by
        rw [h2]; ring
      have e : ∀ N, sc (u (N + 2)) (ap m u D ^ (N + 2) - ap m u (D + 1) ^ (N + 2)) =
        sc (u (N + 2)) (ap m u D ^ (N + 2)) - sc (u (N + 2)) (ap m u (D + 1) ^ (N + 2)) := fun N => by
          unfold sc; ring
      simp only [e, sum_sub_distrib]
      rw [h1, sum_range_succ, h3]; ring
    rw [this]
    refine Ord.sub (Ord.sum _ _ fun N _ => ?_) ((((ap_ord hm _).pow _).mono (by omega)).sc _)
    have flip : Ord (D + 1) (ap m u D - ap m u (D + 1)) := fun p hp => by
      have := ih p hp; simp only [cf_sub] at this ⊢; rw [← neg_sub, this, neg_zero]
    exact ((Ord.pow_sub (ap_ord hm _) (ap_ord hm _) flip (N + 1)).mono (by omega)).sc _

/-- The solution. -/
noncomputable def zeta (m : DS) (u : ℕ → ℂ) : DS := ofCf fun p => cf (ap m u (p.1 + p.2)) p

theorem zeta_ap (hm : Ord 1 m) (D : ℕ) : Ord (D + 1) (zeta m u - ap m u D) := fun p hp => by
  simp only [cf_sub, zeta, cf_ofCf]
  obtain ⟨k, rfl⟩ : ∃ k, D = p.1 + p.2 + k := ⟨D - (p.1 + p.2), by omega⟩
  clear hp
  induction k with
  | zero => simp
  | succ k ih =>
    have := ap_step (u := u) hm (p.1 + p.2 + k) p (by omega)
    rw [cf_sub] at this
    rw [← add_assoc, ← sub_add_sub_cancel _ (cf (ap m u (p.1 + p.2 + k)) p), ih, zero_add, ← neg_sub, this, neg_zero]

theorem zeta_ord (hm : Ord 1 m) : Ord 1 (zeta m u) := fun p hp => by
  have := zeta_ap (u := u) hm 0 p hp; simpa [ap] using this

/-- ζ solves ζ + Σ_{N≥2} u_N ζ^N = m, i.e. v(ζ) = m. The sum is finite in each degree. -/
theorem zeta_eq (hm : Ord 1 m) (D : ℕ) :
    Ord (D + 2) (zeta m u + ∑ N ∈ range D, sc (u (N + 2)) (zeta m u ^ (N + 2)) - m) := by
  have a := zeta_ap (u := u) hm (D + 1)
  have b := zeta_ap (u := u) hm D
  have : zeta m u + ∑ N ∈ range D, sc (u (N + 2)) (zeta m u ^ (N + 2)) - m =
      (zeta m u - ap m u (D + 1)) +
        ∑ N ∈ range D, sc (u (N + 2)) (zeta m u ^ (N + 2) - ap m u D ^ (N + 2)) := by
    have e : ∀ N, sc (u (N + 2)) (zeta m u ^ (N + 2) - ap m u D ^ (N + 2)) =
      sc (u (N + 2)) (zeta m u ^ (N + 2)) - sc (u (N + 2)) (ap m u D ^ (N + 2)) := fun N => by unfold sc; ring
    simp only [e, sum_sub_distrib, ap]; ring
  rw [this]
  exact a.add (Ord.sum _ _ fun N _ =>
    ((Ord.pow_sub (zeta_ord hm) (ap_ord hm _) b (N + 1)).mono (by omega)).sc _)

theorem ap_symm (hs : Sym m) (D : ℕ) : Sym (ap m u D) := by
  induction D with
  | zero => intro p; simp [ap]
  | succ D ih => intro p; simp only [ap, cf_sub, cf_sum, cf_sc, hs p, (ih.pow _) p]
theorem zeta_symm (hs : Sym m) : Sym (zeta m u) := fun p => by
  simp only [zeta, cf_ofCf, Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1]; exact ap_symm hs _ p

theorem ap_odd (ho : OddS m) (hu : ∀ N, Even N → u N = 0) (D : ℕ) : OddS (ap m u D) := by
  induction D with
  | zero => intro p _; simp [ap]
  | succ D ih =>
    intro p hp
    simp only [ap, cf_sub, cf_sum, cf_sc, ho p hp, zero_sub, neg_eq_zero]
    refine sum_eq_zero fun N _ => ?_
    rcases Nat.even_or_odd (N + 2) with h | h
    · rw [hu _ h, zero_mul]
    · obtain ⟨t, ht⟩ := h; rw [ht, (ih.pow t).2 p hp, mul_zero]
theorem zeta_odd (ho : OddS m) (hu : ∀ N, Even N → u N = 0) : OddS (zeta m u) := fun p hp => by
  simp only [zeta, cf_ofCf]; exact ap_odd ho hu _ p hp

/-- Restriction to the diagonal z=w=T. -/
theorem coeff_diag (F : DS) (N : ℕ) : PowerSeries.coeff N (Phi 1 1 F) = ∑ p ∈ antidiagonal N, cf F p := by
  simp [Phi]

theorem diag_ord {K : ℕ} {F : DS} (h : Ord K F) (N : ℕ) (hN : N < K) : PowerSeries.coeff N (Phi 1 1 F) = 0 := by
  rw [coeff_diag]; exact sum_eq_zero fun p hp => h p (by rw [HasAntidiagonal.mem_antidiagonal.mp hp]; exact hN)

/-- ζ(z,z)=z, provided u_N are the diagonal sums of m (i.e. v(T)=m(T,T)) and v₁=1. -/
theorem zeta_diag (hm : Ord 1 m) (h1 : ∑ p ∈ antidiagonal 1, cf m p = 1)
    (hu : ∀ N, ∑ p ∈ antidiagonal (N + 2), cf m p = u (N + 2)) (N : ℕ) :
    ∑ p ∈ antidiagonal N, cf (zeta m u) p = if N = 1 then 1 else 0 := by
  set y := Phi 1 1 (zeta m u) with hy
  rw [← coeff_diag, ← hy]
  have y0 : PowerSeries.coeff 0 y = 0 := diag_ord (zeta_ord hm) 0 (by omega)
  suffices h : ∀ K, PowerSeries.X ^ K ∣ y - PowerSeries.X by
    have := PowerSeries.X_pow_dvd_iff.mp (h (N + 1)) N (by omega)
    rw [map_sub, sub_eq_zero] at this; rw [this, PowerSeries.coeff_X]
  have yX : PowerSeries.X ∣ y := by
    rw [PowerSeries.X_dvd_iff]; simpa using y0
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    rw [PowerSeries.X_pow_dvd_iff]
    intro M hM
    have key := diag_ord (zeta_eq (u := u) hm M) M (by omega)
    have sumc : PowerSeries.coeff M (Phi 1 1 (zeta m u + ∑ N ∈ range M, sc (u (N + 2)) (zeta m u ^ (N + 2)) - m)) =
        PowerSeries.coeff M y + ∑ N ∈ range M, u (N + 2) * PowerSeries.coeff M (y ^ (N + 2)) -
          PowerSeries.coeff M (Phi 1 1 m) := by
      have pw : ∀ N, PowerSeries.coeff M (y ^ (N + 2)) = ∑ p ∈ antidiagonal M, cf (zeta m u ^ (N + 2)) p := fun N => by
        rw [hy, ← Phi_pow, coeff_diag]
      have yc : PowerSeries.coeff M y = ∑ p ∈ antidiagonal M, cf (zeta m u) p := by rw [hy, coeff_diag]
      simp only [pw, yc, coeff_diag, cf_sub, cf_add, cf_sum, cf_sc, sum_sub_distrib, sum_add_distrib, mul_sum]
      congr 2
      exact sum_comm
    rw [sumc] at key
    have pp : ∀ N, PowerSeries.coeff M (y ^ (N + 2)) = PowerSeries.coeff M ((PowerSeries.X : PowerSeries ℂ) ^ (N + 2)) :=
      fun N => by
        have d1 : PowerSeries.X ^ (K + 1) ∣ y ^ (N + 2) - PowerSeries.X ^ (N + 2) := by
          have : ∀ n, PowerSeries.X ^ (K + n) ∣ y ^ (n + 1) - PowerSeries.X ^ (n + 1) := fun n => by
            induction n with
            | zero => simpa using ih
            | succ n ihn =>
              have : y ^ (n + 1 + 1) - PowerSeries.X ^ (n + 1 + 1) =
                (y ^ (n + 1) - PowerSeries.X ^ (n + 1)) * y + PowerSeries.X ^ (n + 1) * (y - PowerSeries.X) := by ring
              rw [this]
              refine dvd_add ?_ ?_
              · rw [← add_assoc, pow_succ]; exact mul_dvd_mul ihn yX
              · rw [show K + (n + 1) = (n + 1) + K by ring, pow_add]; exact mul_dvd_mul_left _ ih
          exact (pow_dvd_pow _ (by omega)).trans (this (N + 1))
        have := PowerSeries.X_pow_dvd_iff.mp d1 M hM
        rwa [map_sub, sub_eq_zero] at this
    simp only [pp, PowerSeries.coeff_X_pow] at key
    rw [map_sub, PowerSeries.coeff_X]
    rcases M with _ | _ | M
    · simpa using y0
    · simp only [coeff_diag] at key
      rw [show 0 + 1 = 1 from rfl, h1] at key
      simpa using key
    · rw [show M + 1 + 1 = M + 2 from rfl, coeff_diag m, hu M] at key
      simp only [mul_ite, mul_one, mul_zero] at key
      rw [sum_eq_single M (fun b _ hb => if_neg (by omega)) (fun h => absurd (mem_range.mpr (by omega)) h)] at key
      simp at key ⊢; linear_combination key

/-! ### The factor cos d -/

noncomputable def cosS (d : DS) : DS :=
  ofCf fun p => ∑ i ∈ range (p.1 + p.2 + 1), ((-1) ^ i / ((2 * i).factorial : ℂ)) * cf (d ^ (2 * i)) p

theorem cosS_symm {d : DS} (h : Asym d) : Sym (cosS d) := fun p => by
  simp only [cosS, cf_ofCf, Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1]
  refine sum_congr rfl fun i _ => ?_
  have : Sym (d ^ (2 * i)) := by rw [pow_mul, sq]; exact (h.mul h).pow i
  rw [this p]
theorem cosS_even {d : DS} (h : OddS d) : EvenS (cosS d) := fun p hp => by
  simp only [cosS, cf_ofCf]
  exact sum_eq_zero fun i _ => by rw [(h.pow i).1 p hp, mul_zero]
theorem cosS_diag {d : DS} (h : Asym d) (N : ℕ) :
    ∑ p ∈ antidiagonal N, cf (cosS d) p = if N = 0 then 1 else 0 := by
  have d0 : Phi 1 1 d = 0 := by
    ext M; rw [coeff_diag, map_zero]
    have sw : ∑ p ∈ antidiagonal M, cf d p.swap = ∑ p ∈ antidiagonal M, cf d p :=
      sum_bij' (fun p _ => p.swap) (fun p _ => p.swap)
        (fun p h => by rw [HasAntidiagonal.mem_antidiagonal] at h ⊢; simpa [add_comm] using h)
        (fun p h => by rw [HasAntidiagonal.mem_antidiagonal] at h ⊢; simpa [add_comm] using h)
        (fun p _ => Prod.swap_swap p) (fun p _ => Prod.swap_swap p) (fun p _ => rfl)
    rw [sum_congr rfl (fun p _ => h p), sum_neg_distrib] at sw
    exact self_eq_neg.mp sw.symm
  have e : ∑ p ∈ antidiagonal N, cf (cosS d) p =
      ∑ i ∈ range (N + 1), ((-1) ^ i / ((2 * i).factorial : ℂ)) * PowerSeries.coeff N (Phi 1 1 d ^ (2 * i)) := by
    simp only [← Phi_pow, coeff_diag, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p hp => by
      rw [cosS, cf_ofCf, HasAntidiagonal.mem_antidiagonal.mp hp]
  rw [e, d0, sum_range_succ', sum_eq_zero (fun i _ => by rw [zero_pow (by omega), map_zero, mul_zero])]
  simp [PowerSeries.coeff_one]

end Treschev
