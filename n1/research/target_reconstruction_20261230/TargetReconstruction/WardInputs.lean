import TargetReconstruction.Root
import TargetReconstruction.WardInputs.Compose
import TargetReconstruction.WardInputs.Mean
import TargetReconstruction.WardInputs.Operator
import TargetReconstruction.WardInputs.Orthogonal
import TargetReconstruction.WardInputs.Real
import TargetReconstruction.WardInputs.Vanish

/-! # The charges of the sectors from one Ward identity for the average -/

namespace TargetReconstruction
open Ward

/-- If the varied words have expectation zero in the theory of the average, then almost every sector has charges on words, with their adjoints and variations. -/
theorem sectorWard : SectorWard := sectorWard_of invariantNode meanNode orthogonalNode vanishNode adjointNode operatorNode

/-- The clauses on the charges of the sectors in `Inputs` follow from the Ward identity of the averaged correlations and the limits of the currents. -/
theorem inputsFromWard : InputsFromWard := inputsFromWard_of sectorWard realWardNode realRotationNode

/-- **The root from the Ward identity.** The target theorem follows from `WardInputs`, which lists what the other steps still have to supply. -/
theorem superYangMills_of_wardInputs (X : WardInputs) : Paper.SuperYangMills := superYangMills_of_inputs (X.toInputs (inputsFromWard X))

end TargetReconstruction
