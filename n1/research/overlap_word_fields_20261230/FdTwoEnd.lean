import FdTwoRate
import FdLetterEnd

/-!
# Positive-time chessboard estimates produce the sharp kernel and the real-time field
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift SlabTransfer OsReflection SlabCoefficients SlabDensity
namespace FieldReconstruction
variable {T : Theory}

theorem two_field : TwoFieldClaim := by
  intro T B L R M P C S h s b a k m
  letI := S.normed
  letI := S.inner
  intro U v y
  obtain ⟨E,e,d,l⟩ := letter_field B M P C S s b a k m U v y
  have t : ShiftedWords B C E := by
    intro u p i
    rw [e,e,v u p]
  have z : SlabCoefficients.Gram E (OsReflection.kernel R h) := by
    intro j i
    rw [e,e,U.inner_map_map,k.2.1]
  have g : Dense (Submodule.span ℂ (Set.range fun i => (E i : T.H)) : Set T.H) := by
    simp only [e]
    exact os_dense S k U
  refine ⟨E,e,d,fun D w f i x r => ?_⟩
  exact l D w f i x (probe_bound B C E _ g t (retreat_words M C m.2) z _ r)

#print axioms FieldReconstruction.two_field
end FieldReconstruction
