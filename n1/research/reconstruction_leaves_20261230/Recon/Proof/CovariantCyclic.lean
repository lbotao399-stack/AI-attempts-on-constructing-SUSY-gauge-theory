import Recon.Compose.Lorentz
import Recon.Compose.Moves
import Recon.Proof.TubeContinuation
import Recon.Proof.Generated
import Recon.Proof.TubeLorentz
import Recon.Proof.MovesOfWords
import Recon.Proof.SpinWords
import Recon.Proof.BoostFamily
import Recon.Proof.FieldMoves

/-! # The leaf `CovariantCyclic` -/

namespace Recon

theorem spinPoints : SpinPoints := spinPoints_of movesOfWords spinWords

theorem boostPoints : BoostPoints := boostPoints_of movesOfWords (boostFamily tubeLorentz)

/-- The Lorentz group moves the fields, and local fields create a dense set of vectors from the vacuum. -/
theorem covariantCyclic : LatticeDag.FieldNodes.CovariantCyclic :=
  covariantCyclic_of_nodes heatExists allPointVectors vacuumFixed energyPositive coneOfHalf allOneField generated tubeLorentz spinPoints boostPoints
    (fieldMoves tubeLorentz)

end Recon
