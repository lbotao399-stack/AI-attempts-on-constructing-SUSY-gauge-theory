import VcStatements
import AmFinal

/-!
# The vacuum determines the only possible lift
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum
namespace VacuumCorner
variable {T : Theory}

variable {z y B C : T.H →L[ℂ] T.H}
variable {A D X Y : Module.End ℂ T.U.smooth}

theorem lift_unique (s : Seed T) (p : Lifts T z B) (q : Lifts T z C) : B = C :=
  separating s B C p.1 q.1
    ((p.2 _ s.vacuum_trans).trans (q.2 _ s.vacuum_trans).symm)

theorem star_lift (s : Seed T) (k : Corner T z) (h : Lifts T z B) :
    Lifts T z.adjoint B.adjoint := by
  refine ⟨star_test s h.1,?_⟩
  intro v hv
  apply fixed_eq (sent s (star_test s h.1) hv) (k.2.1 _)
  intro w hw
  rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,h.2 w hw]

theorem mul_lift (s : Seed T) (l : Corner T y) (p : Lifts T z B) (q : Lifts T y C) :
    Lifts T (z.comp y) (B.comp C) := by
  refine ⟨product s p.1 q.1,?_⟩
  intro v hv
  rw [ContinuousLinearMap.comp_apply,q.2 v hv,p.2 _ (l.1 _)]
  rfl

#print axioms VacuumCorner.lift_unique
#print axioms VacuumCorner.star_lift
#print axioms VacuumCorner.mul_lift
end VacuumCorner
