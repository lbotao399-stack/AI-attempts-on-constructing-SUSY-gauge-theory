import QlClosed
import QlDomains

/-!
# The closed supercharges and their Hilbert adjoints reduce the bounded weak commutant
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

theorem closed : ClosedClaim := by
  intro T s d B h a
  have c := (domains s d a).1
  have k := (dotted d a).neg
  have e := dual_row d a
  have u := smooth_graph s k e h
  have v := smooth_graph s k e (star_test s h)
  have w : Reduces T B.adjoint.adjoint (op T (T.Q a)) := by
    rw [ContinuousLinearMap.adjoint_adjoint]
    exact u
  exact ⟨pass_closure c u,adjoint_reduces s c v,pass_closure c v,adjoint_reduces s c w⟩

theorem lift : LiftClaim := by
  intro T s d z k
  obtain ⟨B,⟨h,j,_⟩,_⟩ := VacuumCorner.isometry s z k
  refine ⟨B,⟨h,j,fun a => ?_⟩,fun C m => lift_unique s m.1 h⟩
  have t := closed s d B h.1 a
  exact ⟨t.1,t.2.1⟩

#print axioms ChargeLift.closed
#print axioms ChargeLift.lift
end ChargeLift
