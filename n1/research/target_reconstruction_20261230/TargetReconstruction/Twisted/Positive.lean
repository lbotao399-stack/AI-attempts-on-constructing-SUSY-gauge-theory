import TargetReconstruction.Twisted.Compose
import TargetReconstruction.Twisted.SignedSeam
import TargetReconstruction.Twisted.SignedHeatSplit
import TargetReconstruction.Twisted.SignedTame
import TargetReconstruction.Twisted.HaarTwist
import TargetReconstruction.Twisted.Swap
import TargetReconstruction.Auxiliary.Positive

/-! # `AuxiliaryTwist` without hypotheses

The finite inequality `|auxiliaryP| ≤ auxiliaryA` on every even lattice. The comparison of the
two partition functions of the target with the auxiliary ones (`Energy.TwistCompared`) is an
estimate and is not proved here. -/

namespace TargetReconstruction.Step05

theorem signedFibre : SignedFibre :=
  signedFibre_of heatFlow (flowGram matrixFlow) signedSymmetries signedSeamMove signedHeatSplit massGram berezinGram

end TargetReconstruction.Step05

namespace TargetReconstruction

/-- The auxiliary partition function with the flux and the periodic gluino is bounded by the one
without flux and with the antiperiodic gluino. -/
theorem auxiliaryTwist : AuxiliaryTwist :=
  Step05.auxiliaryTwist_of Step05.signedFibre Step05.signedTame Step05.haarTwist Step05.swapSigned Step05.swapFlux

end TargetReconstruction
