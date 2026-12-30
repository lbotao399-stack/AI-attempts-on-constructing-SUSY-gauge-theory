import XuGap.AxialTransform
import XuGap.DottedColumns

/-!
# The determinant-one diagonal lift at the actual boost energy
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped InnerProductSpace ComplexConjugate ENNReal Classical

namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

theorem spinUnit_real (i : Fin 2) : conj (spinUnit i) = spinUnit i := by
  ext k
  simp [spinUnit,Pi.single_apply]

variable [MeasurableSpace Λ] (B : SpinKinematics Z.action) (t : ℝ)

end XuGap
