import D4Bridge.ChartNames
import XuGap.DetectParity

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

theorem detect_of_real_tests (k : C.realTests) (kt : C.allTests) : slotDetection C := by
  intro p v h t
  obtain ⟨f,hf,hr,rfl⟩ := kt t
  simpa only [MultipletChart.readTest,LinearMap.add_apply,LinearMap.smul_apply,k f hf hr,
    smul_zero, add_zero] using h f hf

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R)

include P in
theorem exhausts_iff : C.exhausts ↔ pointLabels C :=
  ⟨names_of_sign P.sign P.test,exhausts_of_points (labels_parity P.label)⟩

#print axioms XuGap.NativeSchwartz.labels_parity
#print axioms XuGap.NativeSchwartz.detect_of_real_tests
#print axioms XuGap.NativeSchwartz.exhausts_iff
end XuGap.NativeSchwartz
