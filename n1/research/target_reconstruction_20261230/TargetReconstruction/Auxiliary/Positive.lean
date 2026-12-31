import TargetReconstruction.Auxiliary.Split
import TargetReconstruction.Auxiliary.Integrand
import TargetReconstruction.Auxiliary.Symmetries
import TargetReconstruction.Auxiliary.Heat
import TargetReconstruction.Auxiliary.Haar
import TargetReconstruction.Auxiliary.MatrixFlow
import TargetReconstruction.Auxiliary.FlowGram
import TargetReconstruction.Auxiliary.MassGram
import TargetReconstruction.Auxiliary.BerezinGram
import TargetReconstruction.Auxiliary.SeamMove
import TargetReconstruction.Auxiliary.HeatSplit

/-! # The auxiliary integral is reflection positive (Step 5, exact part)

A closed theorem on finitely many integrals: for every coupling, every nonnegative cutoff function, every `u ≥ 0` and every real additive mass. The comparison of this integral with the one of
`Paper.Target` (`Compared`) is an estimate and stays open; so Step 5 is not finished. -/

namespace TargetReconstruction.Step05

/-- The integral over the gluino is positive on finite families of links that agree in the planes. -/
theorem fibre : Fibre :=
  fibre_of heatFlow (flowGram matrixFlow) symmetries seamMove heatSplit massGram berezinGram

/-- **The auxiliary integral is reflection positive.** -/
theorem auxiliaryPositive : AuxiliaryPositive :=
  auxiliaryPositive_of fibre haarGram tameIntegrand

end TargetReconstruction.Step05
