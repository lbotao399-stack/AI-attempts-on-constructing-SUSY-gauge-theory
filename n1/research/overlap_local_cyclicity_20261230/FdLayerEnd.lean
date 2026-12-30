import FdLayerStep
import FdLayerSharp
import FdLayerColumns
import FdLayerTarget
import ToVPacket

/-!
# Local totality directly from split scalar Gram columns
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift
namespace FieldReconstruction


theorem raw_members : RawOrderedClaim := by
  intro T I B C E K J A F c s g r q d a p
  exact ordered_members B C E K J A F c s g r q d (orthogonal_test B a q d p)

theorem ordered_total : OrderedTotalClaim := by
  intro T I B C E K J A F c s g r q d a p e D hv k h
  have m := raw_members B C E K J A F c s g r q d a p e D hv k
  have y := word_dense B c
  apply EuclideanTotal.dense_total (T := withField T F) y
  rintro _ ⟨i,rfl⟩
  exact cover_columns (T := T) y g m i (h i)

#print axioms FieldReconstruction.raw_members
#print axioms FieldReconstruction.ordered_total
end FieldReconstruction
