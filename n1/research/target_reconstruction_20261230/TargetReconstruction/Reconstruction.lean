import TargetReconstruction.Reconstruction.Compose
import TargetReconstruction.Reconstruction.Axioms
import TargetReconstruction.Reconstruction.Poincare
import TargetReconstruction.Reconstruction.Cone
import TargetReconstruction.Reconstruction.Regular
import TargetReconstruction.Reconstruction.Cyclic
import TargetReconstruction.Reconstruction.Fields
import TargetReconstruction.Reconstruction.EuclideanPoints
import TargetReconstruction.Reconstruction.TubeShift
import TargetReconstruction.Reconstruction.Tube
import TargetReconstruction.Reconstruction.FullBoundary
import Recon.Proof.WordSpace
import Recon.Proof.PoincareAction
import Recon.Proof.RealTimeFields
import Recon.Proof.CovariantCyclic
import Recon.Proof.TubeContinuation
import Recon.Proof.Swap

/-! # Reconstruction from Euclidean correlation functions (Steps 19 and 20)

`Euclidean` correlation functions give a theory with the clauses of `Paper.IsWightman` (without uniqueness of the vacuum) and `Regular`.
The statement assumes invariance under all rotations. In the programme this invariance comes from Step 17, whose energy-momentum cone comes from
the charges. This theorem proves the cone from the rotations, so it cannot supply Step 17. -/

namespace TargetReconstruction.Donor

/-- The donor theorems give a theory at real time for all label spaces. -/
theorem built : Built := built_of (fun V _ _ => Recon.wordSpace (Label := V)) (fun V _ _ => Recon.poincareAction (Label := V))
  (fun V _ _ => Recon.realTimeFields (Label := V)) (fun V _ _ => Recon.covariantCyclic (Label := V))
  (fun V _ _ => Recon.tubeContinuation (Label := V)) (fun V _ _ => Recon.swap (Label := V))

/-- `Wightman` for all theories that the donors give. -/
theorem wightman : ForOld TargetReconstruction.Wightman :=
  wightman_of closedCone tubeShift fullBoundary tubeCoordinates poincareCoordinates fieldCoordinates cyclicCoordinates

end TargetReconstruction.Donor

namespace TargetReconstruction

/-- **`Reconstruction`.** Euclidean correlation functions give a theory with `Wightman` and `Regular`, and its functions in the tube are the
given ones at Euclidean points. -/
theorem reconstruction : Reconstruction :=
  Donor.reconstruction_of Donor.toAxioms Donor.built Donor.wightman Donor.regularCoordinates Donor.euclideanCoordinates

end TargetReconstruction
