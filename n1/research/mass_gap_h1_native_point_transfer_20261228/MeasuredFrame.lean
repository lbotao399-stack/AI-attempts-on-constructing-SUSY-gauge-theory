import D4Bridge.MeasuredQuartic
import D4Bridge.BasisPolynomials
import D4Bridge.ThreeTransforms

/-! Assemble the measured tensor frame and show that every frame on this chart yields the same four groups of observations. -/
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

abbrev SpinFrameData (C : MultipletChart Z F) (B : SpinKinematics Z.action)
    (K : TensorBasis V) :=
  Σ R : PointLorentz C B, Σ P : PointParity R, Subtype (fun _ : SpecialTensor R => TensorLaw P K)

def frameReadings (C : MultipletChart Z F) (B : SpinKinematics Z.action) (K : TensorBasis V) :=
  (∀ p v, Z.fields.parity (C.label p v) = p) ∧ B.chargeLaw ∧
    readBasis C B K ∧ threeTransforms C B

def measuredFrame (det : slotDetection C) (cover : pointLabels C)
    (h : frameReadings C B K) : SpinFrameData C B K :=
  let par := labels_parity h.1
  let poly := basis_diagonal par det cover h.2.2.1
  let law := (three_iff_laws par det cover poly).mp h.2.2.2
  let Q := recovered_law par det cover poly law.2
  let P := measuredParity par det cover h.2.1 law.1 h.1
  ⟨_,P,measuredQuartic P det Q.1 Q.2,(basis_read_iff P det).mpr h.2.2.1⟩

omit [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ] in
theorem readings_from_frame (det : slotDetection C) (f : SpinFrameData C B K) :
    frameReadings C B K := by
  obtain ⟨R,P,Y,D⟩ := f
  obtain ⟨h,t⟩ := quartic_chart Y
  exact ⟨P.label,lorentz_charge R,(basis_read_iff P det).mp D,
    three_of_laws R.current (tensor_character h t)⟩

#print axioms XuGap.NativeSchwartz.SpinFrameData
#print axioms XuGap.NativeSchwartz.frameReadings
#print axioms XuGap.NativeSchwartz.measuredFrame
#print axioms XuGap.NativeSchwartz.readings_from_frame
end XuGap.NativeSchwartz
