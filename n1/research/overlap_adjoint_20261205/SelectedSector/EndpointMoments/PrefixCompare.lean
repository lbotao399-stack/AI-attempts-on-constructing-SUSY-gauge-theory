import SelectedSector.PositiveSeries

/-! Abel summation keeps the cancellations within each initial
segment. No individual comparison at positive degree is required. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

open Finset
variable {K n : ℕ} {a b : ℕ → ℝ} {t T c : ℝ}

theorem compare_prefixes {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (order : ∀ k ≤ K, (∑ j ∈ Finset.range k, a j) ≤ ∑ j ∈ Finset.range k, b j) :
    (∑ j ∈ Finset.range K, u^j * a j) ≤ ∑ j ∈ Finset.range K, u^j * b j := by
  have lhs := Finset.sum_range_by_parts (fun j => u^j) a K
  have rhs := Finset.sum_range_by_parts (fun j => u^j) b K
  simp only [smul_eq_mul] at lhs rhs
  rw [lhs,rhs]
  refine sub_le_sub (mul_le_mul_of_nonneg_left (order K le_rfl) (pow_nonneg hu _)) ?_
  refine sum_le_sum fun j hj => mul_le_mul_of_nonpos_left
    (order (j+1) (by have := mem_range.mp hj; omega)) ?_
  rw [pow_succ]
  exact sub_nonpos.mpr (mul_le_of_le_one_right (pow_nonneg hu _) hu')

theorem PlaquetteLaw.preserve_prefixes (p q : PlaquetteLaw n) (j : ℕ)
    (ht : 0 ≤ t) (hT : t ≤ T)
    (h : ∀ k ≤ K, p.truncated j k T ≤ c * q.truncated j k T) :
    p.truncated j K t ≤ c * q.truncated j K t := by
  by_cases hz : T = 0
  · rw [le_antisymm (hT.trans_eq hz) ht,←hz]
    exact h K le_rfl
  have hp := lt_of_le_of_ne (ht.trans hT) (Ne.symm hz)
  let a (i : ℕ) := T^i / i.factorial * p.moment (i+j)
  let b (i : ℕ) := c * (T^i / i.factorial * q.moment (i+j))
  have order : ∀ k ≤ K, (∑ i ∈ Finset.range k, a i) ≤ ∑ i ∈ Finset.range k, b i := by
    intro k hk
    simpa only [truncated,a,b,mul_sum] using h k hk
  have h' := compare_prefixes (div_nonneg ht hp.le) ((div_le_one hp).mpr hT) order
  have s (i : ℕ) : (t/T)^i * T^i = t^i := by rw [←mul_pow,div_mul_cancel₀ _ hz]
  unfold truncated
  rw [mul_sum]
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (h'.trans
    (le_of_eq (sum_congr rfl fun i _ => ?_)))
  · dsimp only [a]
    rw [←mul_assoc,←mul_div_assoc,s]
  · dsimp only [b]
    rw [mul_left_comm,←mul_assoc ((t/T)^i),←mul_div_assoc,s]

theorem PlaquetteLaw.compare_tilts (p q : PlaquetteLaw n) {ε : ℝ}
    (ht : 0 ≤ t) (hT : t ≤ T) (hc : 0 ≤ c)
    (cut : Real.exp (T*((n:ℝ)^4/4800)) ≤ (2:ℝ)^K * ε)
    (h : ∀ k ≤ K, p.truncated 0 k T ≤ c * q.truncated 0 k T) :
    (1-ε) * p.realTilt t ≤ c * q.realTilt t := by
  rw [←p.reading_zero,←q.reading_zero]
  exact (p.partial_relative 0 K ht hT cut).trans ((p.preserve_prefixes q 0 ht hT h).trans
    (mul_le_mul_of_nonneg_left (q.partial_interval 0 K ht).1 hc))

theorem cutoff_exists (T : ℝ) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, Real.exp (T*((n:ℝ)^4/4800)) ≤ (2:ℝ)^K * ε := by
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (Real.exp (T*((n:ℝ)^4/4800))/ε)
    (by norm_num : (1:ℝ) < 2)
  exact ⟨K,(div_le_iff₀ he).mp hK.le⟩

#print axioms XuGap.SelectedSector.compare_prefixes
#print axioms XuGap.SelectedSector.PlaquetteLaw.preserve_prefixes
#print axioms XuGap.SelectedSector.PlaquetteLaw.compare_tilts
#print axioms XuGap.SelectedSector.cutoff_exists
end XuGap.SelectedSector
