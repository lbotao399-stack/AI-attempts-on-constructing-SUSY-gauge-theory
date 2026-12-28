import D4Bridge.MeasuredFrame

/-! The measured Lorentz action, parity and special tensor are unique on the original field space. -/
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
variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
variable {K : TensorBasis V}

omit [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ] in
theorem frame_unique (det : slotDetection C) (f g : SpinFrameData C B K) : f = g := by
  obtain ⟨R,P,Y,D⟩ := f
  obtain ⟨R',P',Y',D'⟩ := g
  obtain rfl := lorentz_unique (labels_parity P.label) det R R'
  obtain rfl := parity_unique P P'
  obtain rfl := special_unique P det Y Y'
  rfl

theorem frame_iff (det : slotDetection C) (cover : pointLabels C) :
    Nonempty (SpinFrameData C B K) ↔ frameReadings C B K :=
  ⟨fun ⟨f⟩ => readings_from_frame det f,fun h => ⟨measuredFrame det cover h⟩⟩

theorem reconstruct_frame (det : slotDetection C) (cover : pointLabels C)
    (f : SpinFrameData C B K) :
    measuredFrame det cover (readings_from_frame det f) = f :=
  frame_unique det _ _

#print axioms XuGap.NativeSchwartz.frame_unique
#print axioms XuGap.NativeSchwartz.frame_iff
#print axioms XuGap.NativeSchwartz.reconstruct_frame
end XuGap.NativeSchwartz
