import D4Bridge.BasisCriterion
import D4Bridge.FrameUniqueness

/-! A basis-free criterion for existence of all frame data. The basis chosen from existence is only one possible choice. -/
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
    (det : slotDetection C) (cover : pointLabels C)
variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
def orbitReadings (C : MultipletChart Z F) (B : SpinKinematics Z.action) : Prop :=
  (∀ p v, Z.fields.parity (C.label p v) = p) ∧ B.chargeLaw ∧
    diagonalOrbits C B ∧ threeTransforms C B

omit [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ] in
include det cover in
theorem orbit_frame_exists (h : orbitReadings C B) :
    ∃ K : TensorBasis V, frameReadings C B K := by
  obtain ⟨K,hK⟩ := basis_of_diagonal (labels_parity h.1) det cover h.2.2.1
  exact ⟨K,h.1,h.2.1,hK,h.2.2.2⟩

include det cover in
theorem orbit_frame_iff : (∃ K : TensorBasis V, Nonempty (SpinFrameData C B K)) ↔
    orbitReadings C B := by
  constructor
  · rintro ⟨K,hK⟩
    obtain ⟨a,b,h,d⟩ := (frame_iff det cover).mp hK
    exact ⟨a,b,basis_diagonal (labels_parity a) det cover h,d⟩
  · intro h
    obtain ⟨K,hK⟩ := orbit_frame_exists det cover h
    exact ⟨K,(frame_iff det cover).mpr hK⟩

def orbitBasis (h : orbitReadings C B) : TensorBasis V := (orbit_frame_exists det cover h).choose

omit [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ] in
theorem orbit_frame_read (h : orbitReadings C B) : frameReadings C B (orbitBasis det cover h) :=
  (orbit_frame_exists det cover h).choose_spec

def orbitFrame (h : orbitReadings C B) : SpinFrameData C B (orbitBasis det cover h) :=
  measuredFrame det cover (orbit_frame_read det cover h)

#print axioms XuGap.NativeSchwartz.orbitReadings
#print axioms XuGap.NativeSchwartz.orbit_frame_exists
#print axioms XuGap.NativeSchwartz.orbit_frame_iff
#print axioms XuGap.NativeSchwartz.orbitBasis
#print axioms XuGap.NativeSchwartz.orbit_frame_read
#print axioms XuGap.NativeSchwartz.orbitFrame
end XuGap.NativeSchwartz
