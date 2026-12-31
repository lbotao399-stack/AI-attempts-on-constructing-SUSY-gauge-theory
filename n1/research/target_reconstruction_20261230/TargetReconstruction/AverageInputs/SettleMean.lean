import TargetReconstruction.AverageInputs.Nodes
import TargetReconstruction.BoundaryValues.Tensor

/-! # The sector mean of a decreasing word -/

namespace TargetReconstruction.Average
open MeasureTheory Paper
noncomputable section

namespace Settle

/-- The tensor product of the tests in a decreasing word has compact, time-ordered support. -/
theorem ordered {V : Type} {w : Word V} (hw : Decreasing w) :
    TimeOrdered (Boundary.tensor fun j => (w.get j).2) := by
  let K := Set.pi Set.univ fun j => tsupport (w.get j).2
  have hc : IsCompact K := isCompact_univ_pi fun j => hw.1 _ (w.get_mem j)
  have hs : tsupport (Boundary.tensor fun j => (w.get j).2) ⊆ K := by
    refine closure_minimal ?_ hc.isClosed
    intro y hy j _
    change ∏ i, (w.get i).2 (y i) ≠ 0 at hy
    exact subset_tsupport _ (Finset.prod_ne_zero_iff.mp hy j (Finset.mem_univ j))
  refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) hs, ?_⟩
  intro y hy i j hij
  exact List.pairwise_iff_get.mp hw.2 i j hij _ (hs hy i trivial) _ (hs hy j trivial)

end Settle

/-- The mean sector value of a decreasing word equals its Euclidean correlation. -/
theorem meanNode : MeanNode := by
  intro V _ _ o G T hT hG S _ P F dec w hw
  let f := Boundary.tensor fun j => (w.get j).2
  have hf : TimeOrdered f := Settle.ordered hw
  obtain ⟨hi, he⟩ := dec.smeared (fun j => (w.get j).1) f hf
  refine ⟨hi, he.trans ?_⟩
  unfold value
  apply integral_congr_ae
  filter_upwards with y
  change f y * T.continued _ (euclidean y) = f y * G _ y _
  by_cases hy : f y = 0
  · simp only [hy, zero_mul]
  rw [hG _ _ y (hf.2 (subset_tsupport _ hy))]

end
end TargetReconstruction.Average
