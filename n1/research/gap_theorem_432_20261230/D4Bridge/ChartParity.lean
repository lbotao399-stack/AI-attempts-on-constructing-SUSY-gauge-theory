import XuGap.AxialTransform
import XuGap.ChartParity

/-! The spin center separates the two test slots even when the chart
is many-to-one. A zero test need not have a preferred parity. -/

noncomputable section

open MeasureTheory Filter Topology Set Metric

open scoped SchwartzMap InnerProductSpace FourierTransform

namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V}

def testParity (C : MultipletChart Z F) : Prop :=
  ∀ (p : Bool) (f : SpaceTest), HasCompactSupport ⇑f → ∀ v,
    Z.fields.grade.core * C.readTest p f v * Z.fields.grade.core =
      if p then -C.readTest p f v else C.readTest p f v

end XuGap.NativeSchwartz
