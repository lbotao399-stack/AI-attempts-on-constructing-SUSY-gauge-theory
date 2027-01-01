import Recon.Compose.Swap
import Recon.Proof.PairBoundary
import Recon.Proof.PointPairing
import Recon.Proof.SwapCompact
import Recon.Proof.SwapLimit
import Recon.Proof.SwapSmooth
import Recon.Proof.TubeContinuation

/-! # The leaf `Swap` -/

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

theorem wedgeExchange : WedgeExchange Label := wedgeExchange_of euclidUnique planeRotation

theorem swapPoints : SwapPoints Label := swapPoints_of wedgeExchange (pairBoundary pointPairing)

/-- Two fields at spacelike distance commute or anticommute. -/
theorem swap : LatticeDag.FieldNodes.Swap Label :=
  swap_of_nodes heatExists allPointVectors vacuumFixed energyPositive coneOfHalf allOneField tubeContinuation swapPoints
    (swapAll_of swapSmooth swapCompact swapLimit)

end Recon
