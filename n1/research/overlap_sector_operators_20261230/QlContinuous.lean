import QlDomain

/-!
# Bounded diagonal action preserves graph closure
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

theorem pass_closure {A : LinearPMap ℂ T.H T.H} (k : A.IsClosable)
    {B : T.H →L[ℂ] T.H} (e : Reduces T B A) : Reduces T B A.closure := by
  let g := fun p : T.H × T.H => (B p.1,B p.2)
  have h : MapsTo g (A.graph : Set (T.H × T.H)) (A.graph : Set (T.H × T.H)) :=
    fun p m => e _ _ m
  intro v w q
  rw [← k.graph_closure_eq_closure_graph] at q ⊢
  exact h.closure (by unfold g; fun_prop) q

#print axioms ChargeLift.pass_closure
end ChargeLift
