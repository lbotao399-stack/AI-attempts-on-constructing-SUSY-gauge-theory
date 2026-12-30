import FdConeIntegral
import FdConeTests
import FdLayerEnd

/-!
# Local totality from separated box tests, finite Gram relations and a sharp-time plane field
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


theorem cone_member : ConeMemberClaim := by
  intro T I E K s r D m b h
  obtain ⟨n,g,X,H,M,d⟩ := h
  apply EuclideanTotal.orthogonal
  intro w hw
  exact cone_annihilates (T := T) d r s fun u hu =>
    Submodule.inner_left_of_mem_orthogonal (m u hu) hw

theorem cone_total : ConeTotalClaim := by
  intro T I B C E K J A F c s g r q d a p e D hv k h
  have m := raw_members B C E K J A F c s g r q d a p e D hv k
  have y := word_dense B c
  have t : ∀ b ∈ D ∪ {b | ConeColumn K D b}, (E b : T.H) ∈ EuclideanTotal.space (withField T F) := by
    rintro b (l|l)
    · exact m b l
    exact cone_member (T := withField T F) (fun i => (E i : T.H)) K y g D m b l
  apply EuclideanTotal.dense_total (T := withField T F) y
  rintro _ ⟨i,rfl⟩
  exact cover_columns (T := T) y g t i (h i)

#print axioms FieldReconstruction.cone_member
#print axioms FieldReconstruction.cone_total
end FieldReconstruction
