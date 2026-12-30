import Recon.Compose.Swap
import Recon.Proof.TubeContinuation
import Recon.Proof.SwapPoints
import Recon.Proof.Rotations
import Recon.Proof.PairBoundary
import Recon.Proof.PointPairing
import Recon.Proof.SwapSmooth
import Recon.Proof.SwapCompact
import Recon.Proof.SwapLimit

/-! # The leaf `Swap` -/

namespace Recon

theorem wedgeExchange : WedgeExchange := wedgeExchange_of euclidUnique planeRotation

theorem swapPoints : SwapPoints := swapPoints_of wedgeExchange (pairBoundary pointPairing)

/-- Two fields at spacelike distance commute or anticommute. -/
theorem swap : LatticeDag.FieldNodes.Swap :=
  swap_of_nodes heatExists allPointVectors vacuumFixed energyPositive coneOfHalf allOneField tubeContinuation swapPoints
    (swapAll_of swapSmooth swapCompact swapLimit)

end Recon
