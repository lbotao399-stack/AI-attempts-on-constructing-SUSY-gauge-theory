import FdGapMembers
import FdGapTarget
import ToVICover

/-!
# Approximate scalar coverage suffices in the original reflection quotient
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift OsReflection GapWords
namespace FieldReconstruction


theorem gap_cover : GapCoverClaim := by
  intro T L R B C h U S k
  letI := S.normed
  letI := S.inner
  intro Y E J A F e c s r d a p hv j cover
  have g (i b : Word R) :
      ⟪(E i : T.H),(E b : T.H)⟫_ℂ = OsReflection.kernel R h i b := by
    rw [e,e,Y.inner_map_map,k.2.1]
  have m := gap_members c s g r d a p ((e _).trans hv) j
  have y : Dense (Submodule.span ℂ (Set.range (fun w : ConeSet R h U =>
      Y (vector S w.val))) : Set T.H) :=
    OSInsertion.reduce (Y.toLinearEquiv.toLinearMap.comp S.read)
      (Y.surjective.denseRange.comp S.dense Y.continuous)
      (fun v => (Y.inner_map_map _ _).trans (k.1 v v)) cover
  apply EuclideanTotal.dense_total (T := withField T F) y
  rintro _ ⟨w,rfl⟩
  have z := m w.val w.property
  rw [e] at z
  exact z

#print axioms FieldReconstruction.gap_cover
end FieldReconstruction
