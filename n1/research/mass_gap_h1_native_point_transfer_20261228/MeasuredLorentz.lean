import D4Bridge.InvolutionTests
import D4Bridge.SlotMeasurements
import D4Bridge.PointCharges
import XuGap.PointParity

/-! Construct the continuum action and parity from compact labels and the measured current and charge laws. -/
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
    (par : testParity C) (det : slotDetection C) (cover : pointLabels C)

def measuredLorentz (d : B.chargeLaw) (ax : C.axialCovariance B) : PointLorentz C B where
  act := pointAction par det cover
  field := image_action par det cover
  axial g u b := action_image par det cover (ax g (u,b))
  left := action_left par det cover d
  right := action_right par det cover d
  charge := B.spin_covariant d

def measuredParity (d : B.chargeLaw) (ax : C.axialCovariance B)
    (lab : ∀ p v, Z.fields.parity (C.label p v) = p) :
    PointParity (measuredLorentz par det cover d ax) where
  sign := pointSign par det cover
  test := point_sign_test par det cover
  label := lab
  rotate := point_sign_rotate par det cover

#print axioms XuGap.NativeSchwartz.measuredLorentz
#print axioms XuGap.NativeSchwartz.measuredParity
end XuGap.NativeSchwartz
