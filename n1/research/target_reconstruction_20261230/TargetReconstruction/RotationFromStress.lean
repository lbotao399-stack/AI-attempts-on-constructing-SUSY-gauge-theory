import TargetReconstruction.Rotation.RateCompose
import TargetReconstruction.Rotation.Generic
import TargetReconstruction.Rotation.BigFlux
import TargetReconstruction.Rotation.Integrate
import TargetReconstruction.Rotation.Circle
import TargetReconstruction.Rotation.Harmonics
import TargetReconstruction.Rotation.Poly
import TargetReconstruction.Rotation.Step
import TargetReconstruction.Rotation.Cone
import TargetReconstruction.Rotation.Word
import TargetReconstruction.Rotation.Pair
import TargetReconstruction.Rotation.Split

/-!
# All rotations from the right angles, the forward cone and the stress tensor

The steps are the statements of `Rotation/Nodes.lean` and `Rotation/Rate.lean`; `Rotation/RateCompose.lean` puts them together.
-/

namespace TargetReconstruction
open Rotation

/-- **Step 17 from the Ward identity of the stress tensor.** -/
theorem rotationFromStress : RotationFromStress :=
  rotationFromStress_of (stressIsPair_of pointSpectral)
    (stressRate_of (pairFinite_of finiteHarmonics) firstApprox secondApprox quadStep)
    (wordCone_of pointSpectral) wordRate (tailSplit_of pointSpectral)
    (infinitesimalFromGeneric_of bigFlux) rotationFromInfinitesimal

end TargetReconstruction
