import TargetReconstruction.Reconstruction
import TargetReconstruction.Root.Algebra
import TargetReconstruction.Root.Compose
import TargetReconstruction.Root.Laws
import TargetReconstruction.Root.Limit
import TargetReconstruction.Root.Target
import TargetReconstruction.VacuumSectors

/-! # `Paper.SuperYangMills` from the inputs -/

namespace TargetReconstruction

/-- **The root.** The target theorem follows from `Inputs`, which lists what the other steps still have to supply. -/
theorem superYangMills_of_inputs (X : Inputs) : Paper.SuperYangMills :=
  rootNode limitNode lawsNode (targetNode_of algebraNode) reconstruction sectors ⟨X⟩

end TargetReconstruction
