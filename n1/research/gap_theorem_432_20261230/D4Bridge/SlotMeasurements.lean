import D4Bridge.ChartParity
import XuGap.PointParity

/-! Relate the original continuum assumptions to the compact measurements. Exhaustion and point coverage are equivalent in the presence of the physical grading. -/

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

theorem labels_parity (lab : ∀ p v, Z.fields.parity (C.label p v) = p) : testParity C := by
  intro p f hf v
  rw [show C.readTest p f v = (Z.fields.smear (C.label p v) f).act from C.sample f hf p v]
  rw [CoreField.grade_twice _ (Z.fields.odd_even _ f),lab]

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R)

end XuGap.NativeSchwartz
