import TargetReconstruction.ScalingClause
import TargetReconstruction.WickClause

/-! # `Paper.Interacting` from Euclidean data -/

namespace TargetReconstruction

/-- The logarithm of the Euclidean two-point function and one Euclidean Wick defect give all clauses of `Paper.Interacting`. -/
theorem interactionFromEuclidean : InteractionFromEuclidean := Wick.interaction_of_scaling scalingClause

end TargetReconstruction
