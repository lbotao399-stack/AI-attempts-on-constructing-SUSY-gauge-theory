import ChargedWave.Drift

/-! Only outward mixing needs a budget. Negative mixing never worsens the lower estimate for the odd column. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

theorem log_ratio (v : Step) (p : 0 < v.even) (q : 1/2 ≤ v.odd) :
    Real.log v.even - Real.log v.odd ≤ 4 * max v.mix 0 := by
  have r : 0 < v.odd := by linarith
  rw [← Real.log_div p.ne' r.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos p r)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ r]
  have price := mul_le_mul_of_nonneg_left q (le_max_right v.mix 0)
  have id : v.even = v.odd + 2 * v.mix := by unfold Step.even Step.odd; ring
  linarith only [price,id,le_max_left v.mix 0]

variable {s : ℕ → Step} {q : ℕ} {w C : ℝ}

theorem drift_of_positive_part (wp : 0 < w) (p : ∀ j < q, 0 < (s j).even)
    (r : ∀ j < q, 1/2 ≤ (s j).odd)
    (e : |cost s q Step.even - Real.log w| ≤ C)
    (b : 4 * ∑ j ∈ Finset.range q, max (s j).mix 0 ≤ C) : Drift s q w C := by
  refine ⟨wp,p,fun j h => by linarith only [r j h],e,?_⟩
  rw [sub_le_comm]
  refine le_trans ?_ b
  rw [cost, cost, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j h =>
    log_ratio _ (p j (Finset.mem_range.mp h)) (r j (Finset.mem_range.mp h))

theorem drift_of_cap (wp : 0 < w)
    (cap : ∀ j < q, |(s j).diag - 1| ≤ 1/4 ∧ |(s j).mix| ≤ 1/4)
    (e : |cost s q Step.even - Real.log w| ≤ C)
    (b : 4 * ∑ j ∈ Finset.range q, |(s j).mix| ≤ C) : Drift s q w C := by
  apply drift_of_positive_part wp _ _ e
  · apply le_trans _ b
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      max_le (le_abs_self _) (abs_nonneg _)) (by norm_num)
  · intro j h
    unfold Step.even
    linarith only [(abs_le.mp (cap j h).1).1,(abs_le.mp (cap j h).2).1]
  · intro j h
    unfold Step.odd
    linarith only [(abs_le.mp (cap j h).1).1,(abs_le.mp (cap j h).2).2]

end ChargedWave

#print axioms ChargedWave.log_ratio
#print axioms ChargedWave.drift_of_positive_part
#print axioms ChargedWave.drift_of_cap
