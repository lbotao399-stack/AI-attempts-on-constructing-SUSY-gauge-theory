import GsAlgebra

/-!
# The compact spectrum of the actual test algebra
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorSpectrum
variable {T : Theory}

open WeakDual

theorem coordinate_space (s : Seed T) (a : Graded T)
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (b : AlgebraOf T S) :
    ∃ (X : Type) (t : TopologicalSpace X) (_h : @CompactSpace X t),
      @T2Space X t ∧ ∃ g : S ≃⋆ₐ[ℂ] C(X,ℂ), Isometry g := by
  letI := modelAlgebra s a b
  exact ⟨characterSpace ℂ S,inferInstance,inferInstance,inferInstance,
    gelfandStarTransform S,gelfandTransform_isometry S⟩

#print axioms SectorSpectrum.coordinate_space
end SectorSpectrum
