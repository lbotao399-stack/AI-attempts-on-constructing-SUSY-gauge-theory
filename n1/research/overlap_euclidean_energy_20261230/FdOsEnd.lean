import FdOsRetreat
import FdOsSpan
import FdHeatEnd

/-!
# From the reflection quotient and the thermal intertwiner to a total common core
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue ChiralValues
open scoped NNReal
open OsReflection
namespace FieldReconstruction
variable {T : Theory}

theorem thermal_words : ThermalWordsClaim := by
  intro T B L R M C E c d r
  refine word_core E d ?_ (span_core B E d ?_)
  · intro w
    obtain ⟨t,u,h,e⟩ := retreat M C c w
    rw [← e,← r t h u]
    exact heat_smooth B h _
  · intro t h w
    have k := r ⟨t,h.le⟩ h w
    change B.read (heat t) (E w) = _ at k
    rw [k]
    exact Submodule.subset_span (Set.mem_range_self _)

theorem os_core : OsCoreClaim := by
  intro T B L R M C S h a c
  letI := S.normed
  letI := S.inner
  intro P J p j
  refine thermal_words B M C _ c (os_dense S a J) ?_
  intro t ht w
  rw [← j t ht,p]

#print axioms FieldReconstruction.thermal_words
#print axioms FieldReconstruction.os_core
end FieldReconstruction
