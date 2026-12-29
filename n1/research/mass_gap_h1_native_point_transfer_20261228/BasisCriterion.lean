import D4Bridge.SelectedSpin
import D4Bridge.BasisPolynomials

/-! For a detected chart covering the labels, diagonal polynomial measurements produce a graded basis of complete tensor copies. -/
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
include par det cover in
theorem basis_of_diagonal (poly : diagonalOrbits C B) :
    ∃ K : TensorBasis V, readBasis C B K := by
  obtain ⟨K,ht,hp⟩ := graded_basis (point_hull_top par det cover poly)
    (point_sign_rotate par det cover) (point_sign_test par det cover)
  refine ⟨K,hp,?_⟩
  intro g k u z
  have e := image_action par det cover g (K.inject k (spinPairPower _ _ u z))
  rw [ht g k u z] at e
  exact e

variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]

include par det cover in
theorem basis_iff_diagonal : (∃ K : TensorBasis V, readBasis C B K) ↔ diagonalOrbits C B := by
  constructor
  · rintro ⟨K,h⟩
    exact basis_diagonal par det cover h
  exact basis_of_diagonal par det cover

include par det cover in
theorem basis_iff_countable : (∃ K : TensorBasis V, readBasis C B K) ↔
    spinFactors B (pointAction par det cover) ∧ countableShears B (pointAction par det cover) :=
  (basis_iff_diagonal par det cover).trans (diagonal_iff_countable par det cover)

#print axioms XuGap.NativeSchwartz.basis_of_diagonal
#print axioms XuGap.NativeSchwartz.basis_iff_diagonal
#print axioms XuGap.NativeSchwartz.basis_iff_countable
end XuGap.NativeSchwartz
