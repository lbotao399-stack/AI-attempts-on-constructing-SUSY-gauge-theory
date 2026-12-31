import TargetReconstruction.Cone.Nodes
import TargetReconstruction.FluxInputs.AlgebraLabels

namespace TargetReconstruction.Cone

/-- The first parity identity for the target current gives oddness. -/
theorem oddCurrentNode : OddCurrentNode := by
  intro V _ _ o o' j z y t μ α
  exact (Flux.oddNode V o o' j z y t μ α).1

end TargetReconstruction.Cone
