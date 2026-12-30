import DtrDense
import DtrSuff

/-!
# An exact criterion with no disintegration in the test data
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
open ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

variable {C : Central T} {A : Set (Sample T)} {r : A → C.Λ → (T.L × ℂ) →ₗ[ℂ] ℂ}

theorem necessary (l : LabelSpaces T) (h : FiniteTests C) : Observable C := by
  obtain ⟨A,hA,hc,r,a,p⟩ := h
  refine ⟨A,hA,hc,fun n => ?_⟩
  letI := l.dim_finite n
  let b := Module.finBasis ℂ (T.dim n × ℂ)
  let u := Module.finBasis ℂ (T.dim n)
  refine ⟨_,_,b,u,fun t k => ?_⟩
  exact countable_inverse a hA p b ((Finsupp.lapply t).comp u.repr.toLinearMap) k

theorem observable : ObservableClaim := by
  rintro T l f C ⟨F,g⟩
  exact ⟨sufficient l f g,necessary l⟩

#print axioms SourcedLimits.necessary
#print axioms SourcedLimits.observable
end SourcedLimits
