import TargetGradedClusters.Shell

/-! The relative lattice weight is summable at the first integer strictly exceeding the dimension. -/

namespace TargetGradedClusters
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint
open Finset
theorem finite_relative {d : ℕ} (s : Finset (Fin d → ℤ)) :
    ∑ z ∈ s, summand d z ≤ (4:ℝ)^d * 2 := by
  choose k hk using fun z : Fin d → ℤ =>
    exists_nat_pow_near (x:=radius z+1) (y:=(2:ℕ)) (by omega) (by decide)
  have v : ∀ z ∈ s, k z ∈ s.image k := fun z h => mem_image_of_mem k h
  rw [← sum_fiberwise_of_maps_to v]
  have q := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)
  refine le_trans (sum_le_sum (g:=fun j => (4:ℝ)^d*(1/2)^j) ?_) ?_
  · intro j _
    apply shell
    intro z hz
    rw [← (mem_filter.mp hz).2]
    exact hk z
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (q.summable.sum_le_tsum _ (fun j _ => by positivity)).trans_eq
    (q.tsum_eq.trans (by norm_num))

theorem relative (d : ℕ) :
    Summable (summand d) ∧ ∑' z, summand d z ≤ (4:ℝ)^d * 2 := by
  have h (z : Fin d → ℤ) : 0 ≤ summand d z := by unfold summand; positivity
  exact ⟨summable_of_sum_le h finite_relative,Real.tsum_le_of_sum_le h finite_relative⟩

end
end TargetGradedClusters

#print axioms TargetGradedClusters.finite_relative
#print axioms TargetGradedClusters.relative
