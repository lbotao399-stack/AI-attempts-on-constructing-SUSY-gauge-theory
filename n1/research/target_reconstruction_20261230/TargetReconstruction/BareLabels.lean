import TargetReconstruction.OpenInputs
import TargetReconstruction.Bare.Angle
import TargetReconstruction.Bare.Turned
import TargetReconstruction.Bare.Adjoint
import TargetReconstruction.Bare.Labels
import TargetReconstruction.Bare.Reading
import TargetReconstruction.Bare.Quarter
import TargetReconstruction.Bare.Array
import TargetReconstruction.Bare.Turns
import TargetReconstruction.Bare.Reference

/-!
# The lattice fields as bare polynomials

Proofs of the statements in `Statements/BareLabels.lean`. `rootFromBare` is conditional: `BareInputs` contains all steps that are not proved, among them the estimate `NullReference`.
-/

namespace TargetReconstruction

theorem bareTurnMap : BareTurnMap := bareTurnMap_of angleMatrix angleEntries angleGroup
theorem bareAdjointMap : BareAdjointMap := bareAdjointMap_of angleMatrix angleEntries angleGroup
theorem bareArray : BareArray :=
  bareArray_of angleMatrix angleEntries angleGroup bareTurnMap bareAdjointMap bareCountable labelGroup symmetricStable bareReading targetReading
theorem bareTurns : BareTurns := bareTurns_of angleMatrix angleGroup bareTurnMap bareReading bareQuarter
theorem rotationFromReference : RotationFromReference := rotationFromReference_of bareTurnMap bareTurns

/-- **The root theorem with bare polynomials.** Conditional. -/
theorem rootFromBare : RootFromBare := rootFromBare_of bareArray rotationFromReference referenceFromNull rootFromOpen

end TargetReconstruction
