import XuGap.OriginalShortRectGramBound851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators Matrix
open Matrix
variable {X I J K:Type} [PseudoMetricSpace X] [Fintype I] [Fintype J] [Fintype K]
 (xi:I→X)(xj:J→X)(ρ:ℝ)(e:K↪I)
/-- Selecting the literal fixed fine or coarse row block of ambient
C=A†G⁻¹ has no row/column budget loss. This uses the actual coordinate
injection and inherited physical positions. -/
theorem originalShortWeightedRestrictRows851 (A:Matrix I J ℂ)(a:ℝ)
    (hA:originalShortWeightedRows851 xi xj ρ A a):
    originalShortWeightedRows851 (xi∘e) xj ρ (A.submatrix e id) a:=by
  classical
  constructor
  · intro k
    exact hA.1 (e k)
  · intro j
    have he:∑ k:K,‖(A.submatrix e id) k j‖*Real.exp (ρ*dist ((xi∘e) k) (xj j))=
      ∑ i∈Finset.univ.map e,‖A i j‖*Real.exp (ρ*dist (xi i) (xj j)):=by
      rw [Finset.sum_map]
      rfl
    rw [he]
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>by positivity)).trans (hA.2 j)
/-- The two physical blocks are selected from the same ambient inverse
before difference estimation, not independently inverted. -/
theorem originalShortWeightedRestrictDiff851 (A A0:Matrix I J ℂ)(δ:ℝ)
    (h:originalShortWeightedRows851 xi xj ρ (A-A0) δ):
    originalShortWeightedRows851 (xi∘e) xj ρ (A.submatrix e id-A0.submatrix e id) δ:=by
  have hh:=originalShortWeightedRestrictRows851 xi xj ρ e (A-A0) δ h
  exact hh
#print axioms originalShortWeightedRestrictRows851
#print axioms originalShortWeightedRestrictDiff851
end
end XuGap.NativeSchwartz
