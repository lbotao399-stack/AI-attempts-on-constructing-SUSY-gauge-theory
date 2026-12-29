import CommonRing.SourceIdentity
import OddShell.SectorReference

/-! Put the spin and angular data on the supplied chart prior to any quotient specialization. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)
variable [MeasurableSpace Λ]

structure ScalarReference (s : V) where
  spin : SpinKinematics Z.action
  lorentz : PointLorentz C spin
  parity : PointParity lorentz
  angle : AngularReference parity s
  cap : CapLift Z.action

variable [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
attribute [local instance] AngularReference.norm AngularReference.inner
variable {C} {s one : V}

def ScalarReference.complete (a : ScalarReference C s) (det : slotDetection C)
    (sc : PointScalar F s) (un : ScalarIdentity F one) (hn : C.normalizedUnit one)
    (c : FinitePart) {ξ : ℂ} (pos : 0 < ξ.re) (square : (C.mean s)^2 = ξ)
    (w : V) (hw : a.angle.O.collision c s - ξ • one = F.rightHook.q (spinUnit 1) w) :
    MeasuredSectorReference C where
  spin := a.spin
  lorentz := a.lorentz
  parity := a.parity
  reference := a.angle.full c (a.angle.identity det sc un hn c pos square w hw)
  cap := a.cap

#print axioms XuGap.NativeSchwartz.ScalarReference
#print axioms XuGap.NativeSchwartz.ScalarReference.complete
end XuGap.NativeSchwartz
