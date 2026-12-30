import FdTestLift
import FdEnd

/-!
# From single compact word tests to full regularity, covariance and graded locality
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

theorem reconstruct_words : WordReconstructionClaim := by
  intro T I F W d r b a m l p
  exact reconstruct W W d (Or.inr r) d b ((word_star F).mp a)
    ((word_move F).mp m) ((word_lorentz F).mp l) ((word_local F).mp p)

#print axioms FieldReconstruction.reconstruct_words
end FieldReconstruction
