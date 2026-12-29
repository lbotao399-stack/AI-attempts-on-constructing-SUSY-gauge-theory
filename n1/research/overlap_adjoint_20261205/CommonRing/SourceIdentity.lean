import CommonRing.AngularReference
import D4Bridge.ScalarMotion
import D4Bridge.PointAction
import D4Bridge.SlotMeasurements
import XuGap.ScalarFrame

/-! Fix both labels under the original action by the FZ variation and the measured compact unit. -/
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
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
attribute [local instance] sphere_compact

variable {P : PointParity R} {s one : V}
attribute [local instance] AngularReference.norm AngularReference.inner

def AngularReference.identity (a : AngularReference P s) (det : slotDetection C)
    (sc : PointScalar F s) (un : ScalarIdentity F one) (hn : C.normalizedUnit one)
    (c : FinitePart) {ξ : ℂ} (pos : 0 < ξ.re) (square : (C.mean s)^2 = ξ)
    (w : V) (hw : a.O.collision c s - ξ • one = F.rightHook.q (spinUnit 1) w) :
    WilsonIdentity R a.O c s one := by
  have sp : ∀ g, R.act g s = s :=
    scalar_fixed (nativeOriginalOldSpinMultiplet a.Y P.axial) sc (labels_parity P.label) det
  refine ⟨⟨⟨sc.even,fun f hf => labels_parity P.label false f hf _⟩,C.unit_parity un hn,
    sc.scalar,un.trivial,C.unit_entry un hn,?_⟩, sp, ?_, w, ?_, ?_⟩
  · intro g
    have h := R.field g s
    rwa [sp] at h
  · intro g
    apply unique_image (labels_parity P.label) det (R.field g one)
    intro x y
    rw [C.unit_entry un hn,C.unit_entry un hn]
    exact (Z.action.motion g).W.inner_map_map _ _ |>.symm
  · rwa [square]
  · rw [square]
    intro hz
    rw [hz] at pos
    exact lt_irrefl _ pos

#print axioms XuGap.NativeSchwartz.AngularReference.identity
end XuGap.NativeSchwartz
