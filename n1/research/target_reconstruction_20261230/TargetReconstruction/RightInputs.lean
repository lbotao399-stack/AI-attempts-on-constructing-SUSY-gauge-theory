import TargetReconstruction.Statements.RightInputs
import TargetReconstruction.ConeFromFlux
import TargetReconstruction.Cone.UpperVacuum
import TargetReconstruction.RotationFromStress
import TargetReconstruction.AverageInputs

/-!
# The target theorem from the right angles and the stress tensor

`RightInputs` gives `AverageInputs` with the same data, in this order: the vacuum energy density is zero (`rightUpperVacuum`), the forward cone (`coneFromFlux`), all rotations (`rotationFromStress`).
Only then a theorem is used that assumes all rotations. `RightInputs` itself has no proof here.
-/

namespace TargetReconstruction

theorem averageFromRight : AverageFromRight := fun X =>
  have f : FluxLaws X.o X.G X.j X.δ X.z X.y := Cone.rightUpperVacuum X.V X.o X.o' X.G X.j X.d X.δ _ X.z X.y X.w X.right X.labels X.laws X.flux
  rotationFromStress X.V X.o X.G X.T X.S X.n X.right (coneFromFlux X.V X.o X.o' X.j X.d X.δ X.z X.y X.w X.G X.right X.labels X.laws f).1 X.stress

theorem superYangMills_of_rightInputs (X : RightInputs) : Paper.SuperYangMills := superYangMills_of_averageInputs (X.toAverage (averageFromRight X))

theorem rootFromRight : RootFromRight := fun ⟨X⟩ => superYangMills_of_rightInputs X

end TargetReconstruction
