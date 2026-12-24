import Treschev.Germ
import Treschev.Iterate
set_option linter.deprecated false

/-! Passage to the limit in the iteration. -/
open Finset PowerSeries Filter
open scoped ENNReal Topology
namespace Treschev

/-- coefficientwise convergence -/
def Lim (F : ℕ → DS) (G : DS) : Prop := ∀ p, Tendsto (fun n => cf (F n) p) atTop (𝓝 (cf G p))
def LimQ (F : ℕ → PowerSeries ℂ) (G : PowerSeries ℂ) : Prop := ∀ i, Tendsto (fun n => coeff i (F n)) atTop (𝓝 (coeff i G))

section
variable {F G : ℕ → DS} {F' G' : DS}
theorem lim_const (H : DS) : Lim (fun _ => H) H := fun _ => tendsto_const_nhds
theorem Lim.add (h : Lim F F') (h' : Lim G G') : Lim (fun n => F n + G n) (F' + G') := fun p => by
  simp only [cf_add]; exact (h p).add (h' p)
theorem Lim.sub (h : Lim F F') (h' : Lim G G') : Lim (fun n => F n - G n) (F' - G') := fun p => by
  simp only [cf_sub]; exact (h p).sub (h' p)
theorem Lim.mul (h : Lim F F') (h' : Lim G G') : Lim (fun n => F n * G n) (F' * G') := fun p => by
  simp only [cf_mul]
  exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => (h _).mul (h' _)
theorem Lim.rot (h : Lim F F') (ν : ℂ) : Lim (fun n => rot ν (F n)) (rot ν F') := fun p => by
  simp only [cf_rot]; exact (h p).const_mul _
theorem Lim.pow (h : Lim F F') (i : ℕ) : Lim (fun n => F n ^ i) (F' ^ i) := by
  induction i with
  | zero => simp only [pow_zero]; exact lim_const 1
  | succ i ih => simp only [pow_succ]; exact ih.mul h
theorem Lim.comp {c : ℕ → PowerSeries ℂ} {c' : PowerSeries ℂ} (hc : LimQ c c') (o : ∀ n, Ord 1 (F n)) (o' : Ord 1 F') (h : Lim F F') :
    Lim (fun n => comp (c n) (F n)) (comp c' F') := fun p => by
  simp only [cf_comp o', fun n => cf_comp (o n)]
  exact tendsto_finsetSum _ fun i _ => (hc i).mul (h.pow i p)
theorem LimQ.dd {c : ℕ → PowerSeries ℂ} {c' : PowerSeries ℂ} (hc : LimQ c c') : LimQ (fun n => dd (c n)) (dd c') := fun i => by
  simp only [coeff_dd]; exact (hc _).mul_const _

theorem Lim.EE {κ μ : ℂ} {c : ℕ → PowerSeries ℂ} {c' : PowerSeries ℂ} (hc : LimQ c c') (o : ∀ n, Ord 1 (F n)) (o' : Ord 1 F') (h : Lim F F') :
    Lim (fun n => EE κ μ (c n) (F n)) (EE κ μ c' F') := by
  have m : Lim (fun n => mm κ μ (F n)) (mm κ μ F') := (lim_const _).mul ((h.rot _).add (h.rot _))
  have d : Lim (fun n => dm μ (F n)) (dm μ F') := (lim_const _).mul ((h.rot _).sub (h.rot _))
  have C : Lim (fun n => CC μ (F n)) (CC μ F') := Lim.comp (fun _ => tendsto_const_nhds) (fun n => dm_ord (o n)) (dm_ord o') d
  have S : Lim (fun n => SS μ (F n)) (SS μ F') := Lim.comp (fun _ => tendsto_const_nhds) (fun n => dm_ord (o n)) (dm_ord o') d
  have Q0 : Lim (fun n => QQ κ μ (F n) (c n)) (QQ κ μ F' c') := Lim.comp hc (fun n => mm_ord (o n)) (mm_ord o') m
  have Q1 : Lim (fun n => QQ κ μ (F n) (Treschev.dd (c n))) (QQ κ μ F' (Treschev.dd c')) := Lim.comp hc.dd (fun n => mm_ord (o n)) (mm_ord o') m
  have a := ((lim_const (kk κ)).mul Q1).mul C
  have b := ((lim_const ll).mul Q0).mul S
  exact ((a.sub b).rot μ).add ((a.add b).rot μ⁻¹)

theorem fatou {s : ℝ} {B : ℝ≥0∞} (h : Lim F F') (b : ∀ n, nm s (F n) ≤ B) : nm s F' ≤ B := by
  unfold nm
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  have t : Tendsto (fun n => ∑ p ∈ S, ‖cf (F n) p‖ₑ * ENNReal.ofReal s ^ (p.1 + p.2)) atTop
      (𝓝 (∑ p ∈ S, ‖cf F' p‖ₑ * ENNReal.ofReal s ^ (p.1 + p.2))) :=
    tendsto_finsetSum _ fun p _ => ENNReal.Tendsto.mul_const (h p).enorm (Or.inr (by finiteness))
  exact le_of_tendsto' t fun n => (ENNReal.sum_le_tsum S).trans (b n)
end

theorem cf_bound {s B : ℝ} (hs : 0 < s) (hB : 0 ≤ B) {F : DS} (h : nm s F ≤ ENNReal.ofReal B) (p : ℕ × ℕ) :
    ‖cf F p‖ ≤ B / s ^ (p.1 + p.2) := by
  have := (coef_le s F p).trans h
  rw [← ofReal_norm, ← ENNReal.ofReal_pow hs.le, ← ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_le_ofReal_iff hB] at this
  rwa [le_div_iff₀ (by positivity)]

theorem dbl_exp {Y : ℝ} (h0 : 0 ≤ Y) (h1 : Y ≤ 1 / 2) (n : ℕ) : Y ^ 2 ^ n ≤ (1 / 2) ^ n :=
  (pow_le_pow_left₀ h0 h1 _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self.le)

theorem lim_exists {F : ℕ → DS} {s B : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (h : ∀ n, nm s (F (n + 1) - F n) ≤ ENNReal.ofReal (B * (1 / 2) ^ n)) : ∃ G, Lim F G := by
  have : ∀ p, ∃ g, Tendsto (fun n => cf (F n) p) atTop (𝓝 g) := fun p => by
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) (B / s ^ (p.1 + p.2)) (by norm_num) fun n => ?_)
    rw [dist_comm, dist_eq_norm, ← cf_sub]
    exact (cf_bound hs (by positivity) (h n) p).trans (le_of_eq (by ring))
  choose g hg using this
  exact ⟨ofCf g, fun p => by rw [cf_ofCf]; exact hg p⟩

/-- **The limit.** From a sufficiently good start there is a convergent solution. -/
theorem limit_solution {θ K1 : ℝ} {N0 : ℕ} {h0 w0 : ℂ} (hθ : Real.cos (θ / 2) ≠ 0) (hK : 0 ≤ K1)
    {Q : ℕ → PowerSeries ℂ} {Φ : ℕ → DS} {R : ℕ → ℝ} {t ρ0 Y : ℝ} (hρ : 0 < ρ0) (ht : 400 * t ≤ 1) (Y0 : 0 ≤ Y) (Y1 : Y ≤ 1 / 2)
    (q0 : coeff 0 (Q 0) = 1)
    (H : ∀ n, St θ N0 K1 h0 w0 (Q n) (Φ n) (R n) t ∧ ρ0 / 2 ≤ R n ∧ R n ≤ ρ0 ∧
        nm (R n) (EE (ka θ) (mu θ) (Q n) (Φ n)) ≤ ENNReal.ofReal (Y ^ 2 ^ n) ∧
        nm (ρ0 / 2) (Φ (n + 1) - Φ n) ≤ ENNReal.ofReal (Y ^ 2 ^ n) ∧
        n1 (R n) (PowerSeries.subst (vS (Φ n) θ) (Q (n + 1) - Q n)) ≤ ENNReal.ofReal (9 * Y ^ 2 ^ n) ∧
        ∀ i < N0 + 1, coeff i (Q (n + 1) - Q n) = 0) :
    ∃ (q : PowerSeries ℂ) (φ : DS), Sol (ka θ) (mu θ) q φ ∧ Sym φ ∧ OddS φ ∧ Cv (emb q) ∧ Cv φ := by
  have le : ∀ {x y : ℝ}, x ≤ y → ENNReal.ofReal x ≤ ENNReal.ofReal y := ENNReal.ofReal_le_ofReal
  have un : ∀ n a, n1 (ρ0 / 2 / 2) a ≤ n1 (R n) (PowerSeries.subst (vS (Φ n) θ) a) := fun n a => by
    obtain ⟨s, r1, -⟩ := H n
    obtain ⟨-, v0⟩ := vz_of_phi hθ s.sym s.odd s.one
    exact (unsubst (by positivity) v0 (v1_of_phi hθ s.sym s.one) ((n1_mono r1 _).trans (s.dv.trans (le (by linarith)))) a).trans
      (n1_mono r1 _)
  obtain ⟨φ, hφ⟩ := lim_exists (F := Φ) (by positivity : 0 < ρ0 / 2) zero_le_one fun n =>
    (H n).2.2.2.2.1.trans (le (by rw [one_mul]; exact dbl_exp Y0 Y1 n))
  obtain ⟨g, hg⟩ := lim_exists (F := fun n => emb (Q n)) (by positivity : 0 < ρ0 / 2 / 2) (by norm_num : (0 : ℝ) ≤ 9) fun n => by
    rw [← map_sub, ← n1_emb]
    exact (un n _).trans ((H n).2.2.2.2.2.1.trans (le (by have := dbl_exp Y0 Y1 n; linarith)))
  let q : PowerSeries ℂ := PowerSeries.mk fun i => cf g (i, 0)
  have hq : LimQ Q q := fun i => by
    have := hg (i, 0); simp only [cf_emb, if_true] at this
    rw [coeff_mk]; exact this
  have hq' : Lim (fun n => emb (Q n)) (emb q) := fun p => by
    simp only [cf_emb]; split_ifs
    · exact hq _
    · exact tendsto_const_nhds
  have pass : ∀ {f : ℕ → ℂ} {l c : ℂ}, Tendsto f atTop (𝓝 l) → (∀ n, f n = c) → l = c := fun h e =>
    tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => (e n).symm)
  have sym : Sym φ := fun p => tendsto_nhds_unique (hφ p.swap) (by simp only [fun n => (H n).1.sym p]; exact hφ p)
  have h10 : cf φ (1, 0) = 1 := pass (hφ _) fun n => (H n).1.one
  have odd : OddS φ := fun p hp => pass (hφ p) fun n => (H n).1.odd p hp
  refine ⟨q, φ, ⟨fun i hi => pass (hq i) fun n => (H n).1.qe i hi, pass (hq 0) fun n => ?_,
    ⟨fun p hp => pass (hφ p) fun n => (H n).1.zord.1 p hp, h10, by rw [← h10]; exact sym (1, 0)⟩, ?_⟩, sym, odd, ?_, ?_⟩
  · induction n with
    | zero => exact q0
    | succ n ih =>
      have := (H n).2.2.2.2.2.2 0 (by omega)
      rwa [map_sub, ih, sub_eq_zero] at this
  · refine ext_cf fun p => ?_
    rw [cf_zero]
    refine tendsto_nhds_unique (Lim.EE hq (fun n => (H n).1.zord.1) (fun p hp => pass (hφ p) fun n => (H n).1.zord.1 p hp) hφ p) (squeeze_zero_norm (a := fun n => (1 / 2 : ℝ) ^ n / (ρ0 / 2) ^ (p.1 + p.2)) (fun n => ?_) ?_)
    · have e := (nm_mono _ (H n).2.1 _).trans ((H n).2.2.2.1.trans (le (dbl_exp Y0 Y1 n)))
      exact cf_bound (by positivity) (by positivity) e p
    · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).div_const ((ρ0 / 2) ^ (p.1 + p.2))
      rwa [zero_div] at this
  · refine ⟨ρ0 / 2 / 2, by positivity, ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K1 + t)) (fatou hq' fun n => ?_)⟩
    rw [← n1_emb]; exact (un n _).trans (H n).1.qK
  · exact ⟨ρ0 / 2, by positivity, ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := t))
      (fatou hφ fun n => (nm_mono _ (H n).2.1 _).trans (H n).1.f)⟩

end Treschev
