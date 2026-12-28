import D4Bridge.SlotMeasurements
import XuGap.SmoothSpectators

/-! Separate the continuum fields by the given smooth exterior tests with compact detection in place of surjectivity onto the abstract test index. -/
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


def detectedSpectators {I : Type} (E : SmoothSpectators C I)
    (par : testParity C) (det : slotDetection C) : Separated I V where
  eval := E.eval
  detects h := by
    apply point_ext par det
    apply C.total_ext (range Z.euclideanWord) Z.euclidean_total
    rintro _ ⟨l,rfl⟩ _ ⟨r,rfl⟩
    exact E.buffered_eq h l r

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R)

theorem spectator_eq {I : Type} (E : SmoothSpectators C I) (k : C.realTests) (kt : C.allTests) :
    detectedSpectators E (labels_parity P.label) (detect_of_real_tests k kt) =
      E.separated P k kt := rfl

#print axioms XuGap.NativeSchwartz.detectedSpectators
#print axioms XuGap.NativeSchwartz.spectator_eq
end XuGap.NativeSchwartz
