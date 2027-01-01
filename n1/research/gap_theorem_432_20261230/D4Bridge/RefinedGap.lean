import D4Bridge.ProfileCircle
import D4Bridge.RefinedPrimitive
import D4Bridge.RefinedRadial
import XuGap.AxialTransform
import XuGap.BothCircles
import XuGap.ChartAssembly
import XuGap.GraphScale

/-! Use the original physical circles, preserving their single initial
identity and both chiralities. The remaining patch estimate is stated
only for odd slices of weight five halves. -/

noncomputable section

open MeasureTheory Filter Topology Set Metric

open scoped SchwartzMap InnerProductSpace FourierTransform

namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} {v : ℂ} {y : Momentum}

theorem refined_profile (r : fineOdd Z) (d : PhysicalCircle C v y) :
    profileCircle C v y := by
  refine ⟨d.x,d.nonzero,d.vector,d.s,d.f,d.scalar,d.centered,d.K,fun u hu h => ?_⟩
  obtain ⟨z,b,hz,M,⟨L⟩,⟨a⟩⟩ := d.data u hu h
  refine ⟨z,b,hz,M,⟨L⟩,a,fun χ k => ?_⟩
  obtain ⟨R,p⟩ := χ.patch _ k
  exact ⟨fine_primitive r p a.even,fine_radial r d.nonzero hu p L⟩

end XuGap.NativeSchwartz
