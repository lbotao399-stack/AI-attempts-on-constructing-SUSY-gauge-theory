import WtRules
import VcEnd

/-!
# The invariant projection is the unit of the polynomial hull
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace InvariantClosure
variable {T : Theory}


variable {E : T.H → T.U.smooth} {z y : T.H →L[ℂ] T.H}

theorem gen_unit (T : Theory) : Gen T (proj T) (project T) := by
  refine ⟨word T [],Submodule.subset_span ⟨[],by simp [CompactWord],rfl⟩,?_⟩
  intro v
  change (proj T v : T.H) = (proj T (proj T v) : T.H)
  exact (self (fixed_proj v)).symm

theorem poly_unit (T : Theory) : Poly T (proj T) (project T) := of_gen (gen_unit T)

theorem gen_star (s : Seed T) (g : Gen T (proj T) z) : Gen T (proj T) z.adjoint := by
  obtain ⟨A,p,f⟩ := g
  obtain ⟨D,r,d⟩ := dual s p
  have e : z = compOp d := ContinuousLinearMap.ext fun v => (f v).trans (comp_apply d v).symm
  rw [e,comp_star]
  exact ⟨D,r,comp_apply d.symm⟩

#print axioms InvariantClosure.gen_unit
#print axioms InvariantClosure.poly_unit
#print axioms InvariantClosure.gen_star
end InvariantClosure
