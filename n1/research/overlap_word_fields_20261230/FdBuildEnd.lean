import FdBuildAssemble
import FdBuildSmooth
import FdBuildBound
import FdBuildRiesz

/-!
# Existence and uniqueness of smooth smeared fields from weak time transport
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate
namespace FieldReconstruction
variable {T : Theory}

theorem build_field : BuildClaim := by
  intro T B b t d
  obtain ⟨A,a⟩ := hilbert_columns d
  obtain ⟨G,g⟩ := smooth_columns B a t
  obtain ⟨F,r⟩ := assemble g
  exact ⟨F,r,fun _ i => represents_unique i r⟩

theorem scalar_field : ScalarFieldClaim := by
  intro T B b t s
  obtain ⟨F,r,j⟩ := build_field B b t (column_bound s)
  exact ⟨F,⟨r,energy_rule r t,represented_bound s r⟩,fun G i => j G i.1⟩

theorem all_orders_field : AllOrdersClaim := by
  intro T B b t s
  obtain ⟨F,r,j⟩ := build_field B b t (column_bound (zero_graph s))
  exact ⟨F,⟨r,energy_rule r t,represented_orders s r⟩,fun G i => j G i.1⟩

#print axioms FieldReconstruction.build_field
#print axioms FieldReconstruction.scalar_field
#print axioms FieldReconstruction.all_orders_field
end FieldReconstruction
