import OddShell.DottedSL
import OddShell.AnomalyFixed
import XuGap.NativeOriginalB7CompactDottedFrame947

/-! The normalized inverse dotted spin frame acts on the actual algebraic fields without a second covariance input. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V} (D : TensorLaw P B₀)
    (Y : SpecialTensor R)
    (det : slotDetection C)

theorem frame_pair_proper {u : WeylPair} (hu : spinRay u 0 = 1) :
    unitSpin (nativeInverseDottedFrame u) ∧ unitSpin (nativeForwardDottedFrame u) := by
  have h := nativeDottedFrame_norm hu
  constructor <;> simp [unitSpin,spinUnit,Pi.single_apply,nativeInverseDottedFrame,
    nativeForwardDottedFrame] <;> linear_combination h

include D det in
theorem measured_dotted_frame (u : WeylPair) (hu : spinRay u 0 = 1) :
    ∃ e : V ≃ₗ[ℂ] V, DottedAction Y B₀ (nativeInverseDottedFrame u) e.toLinearMap := by
  have fixed := fixed_anomaly_pair R P det
  have h := frame_pair_proper hu
  obtain ⟨_,a⟩ := independent_dotted D Y fixed _ h.1
  obtain ⟨_,b⟩ := independent_dotted D Y fixed _ h.2
  exact a.equiv b (fun x => (nativeDottedFrame_inverse hu x).1)
    (fun x => (nativeDottedFrame_inverse hu x).2)

#print axioms XuGap.NativeSchwartz.frame_pair_proper
#print axioms XuGap.NativeSchwartz.measured_dotted_frame
end XuGap.NativeSchwartz
