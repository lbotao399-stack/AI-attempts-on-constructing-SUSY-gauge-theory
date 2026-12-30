import FdLetterTest
import FdLetterClaim
import FdContactEnd

/-!
# Ordered Euclidean letters give the adjoint and spatial transport of the constructed operator
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift SlabTransfer OsReflection
namespace FieldReconstruction
variable {T : Theory}

theorem letter_field : LetterClaim := by
  intro T B L R M P C S h s b a k m
  letI := S.normed
  letI := S.inner
  intro U v y
  have herm : ∀ j i, conj (OsReflection.kernel R h i j) = OsReflection.kernel R h j i := by
    intro j i
    rw [← k.2.1,← k.2.1,inner_conj_symm]
  obtain ⟨E,e,d,l⟩ := contact_field B M P C S s k m.2 U v y
  refine ⟨E,e,d,fun D w f g i z => ?_⟩
  obtain ⟨u,p⟩ := letter_tests M h P b a herm m.1 D w f g
  exact l _ z i u p

#print axioms FieldReconstruction.letter_field
end FieldReconstruction
