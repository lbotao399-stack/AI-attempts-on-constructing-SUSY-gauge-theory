import D4Bridge.EvenStress
import D4Bridge.RawBlocks
import D4Bridge.RealRead

/-! Read the stress observable in the chart itself. Both choices of
Hodge phase give the same tested tensor. -/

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

def stressLabel (C : MultipletChart Z F) (κ : ℝ) (p : TripleIndex) : ι :=
  C.label false (stressReading F κ Complex.I p)

theorem stress_matching (C : MultipletChart Z F) (κ : ℝ) (p : TripleIndex) :
    C.represents (stressLabel C κ p) (stressReading F κ Complex.I p) := by
  intro f hf
  have e : C.readTest true f (stressReading F κ Complex.I p) = 0 := by
    simp only [MultipletChart.readTest,LinearMap.add_apply,LinearMap.smul_apply,
      stress_even,smul_zero,zero_add]
  rw [e, add_zero]
  exact C.sample f hf false _

end XuGap.NativeSchwartz
