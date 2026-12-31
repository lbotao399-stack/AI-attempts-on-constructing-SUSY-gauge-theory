import TargetProductPeriods.TwoScales

/-! Keep each tensor inside the same compact rectangle, including for zero arity. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ} {D : Box k} {A : ArrayForm (Sites k)} {s : Fin k → Orders}

theorem InBox.on_rectangle {u : Factors k} (hu : InBox u D) (h : Separated D) :
    Boundary.tensor u ∈ testsOn (rectangle D) := by
  have hK : IsCompact (rectangle D) := isCompact_univ_pi h.compact
  refine closure_minimal ?_ hK.isClosed
  intro y hy i _
  by_contra hi
  have hz : u i (y i) = 0 := (outside (h.compact i).isClosed _).mp (hu i) _ hi
  apply hy
  rw [Boundary.tensor_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hz

end
end TargetReconstruction.UniformOrder
