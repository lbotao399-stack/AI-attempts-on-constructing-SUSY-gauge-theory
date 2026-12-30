import Recon.Compose.Lorentz
import Recon.Proof.BoostFamily
import Recon.Proof.FieldMoves
import Recon.Proof.Generated
import Recon.Proof.SpinWords
import Recon.Proof.TubeContinuation

/-! # The leaf `CovariantCyclic` -/

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

theorem spinPoints : SpinPoints Label := spinPoints_of movesOfWords spinWords

theorem boostPoints : BoostPoints Label := boostPoints_of movesOfWords (boostFamily tubeLorentz)

/-- The Lorentz group moves the fields, and local fields create a dense set of vectors from the vacuum. -/
theorem covariantCyclic : LatticeDag.FieldNodes.CovariantCyclic Label :=
  covariantCyclic_of_nodes heatExists allPointVectors vacuumFixed energyPositive coneOfHalf allOneField generated tubeLorentz spinPoints boostPoints
    (fieldMoves tubeLorentz)

end Recon
