import TargetUniformOrder.Carrier

/-! Euclidean coordinates for a configuration space with its original supremum norm. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev ChartSpace (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ X))

def chart (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    ChartSpace X ≃L[ℝ] X :=
  (EuclideanSpace.equiv _ ℝ).trans (Module.finBasis ℝ X).equivFun.symm.toContinuousLinearEquiv

end
end TargetReconstruction.UniformOrder
