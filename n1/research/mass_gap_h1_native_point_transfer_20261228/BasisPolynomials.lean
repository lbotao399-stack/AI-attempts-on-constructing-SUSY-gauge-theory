import D4Bridge.BasisReadings
import D4Bridge.CountableShears

/-! Recover the diagonal orbit hypothesis from the observed spin tensor basis. -/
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
variable (par : testParity C) (det : slotDetection C) (cover : pointLabels C)

variable {K : TensorBasis V}

include par det cover in
theorem basis_turns (h : readBasis C B K) :
    basisTurns B (pointAction par det cover) K := by
  intro g k u z
  exact action_image par det cover (h.2 g k u z)

variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]

include par det cover in
theorem basis_diagonal (h : readBasis C B K) : diagonalOrbits C B := by
  have b := basis_turns par det cover h
  refine (diagonal_iff_countable par det cover).mpr ⟨basis_factors b,fun v => ?_⟩
  obtain ⟨U,d,e⟩ := basis_orbits b v
  exact ⟨fun _ => U,fun _ => d,fun z => ⟨0,e (upperLift B z)⟩⟩

#print axioms XuGap.NativeSchwartz.basis_turns
#print axioms XuGap.NativeSchwartz.basis_diagonal
end XuGap.NativeSchwartz
