import FdHeatGraph

/-!
# Heat core for a dense family stable at positive Euclidean times
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue ChiralValues
namespace FieldReconstruction
variable {T : Theory}

theorem heat_core : HeatCoreClaim := by
  intro T B W d s
  exact ⟨positive_total B W d s,positive_graph B W d s⟩

theorem span_core : SpanCoreClaim := by
  intro T B I E d s
  exact heat_core B _ d (stable_span B E s)

#print axioms FieldReconstruction.heat_core
#print axioms FieldReconstruction.span_core
end FieldReconstruction
