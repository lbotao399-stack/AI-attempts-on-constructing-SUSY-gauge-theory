import QlKernelPair
import QlRealData

/-!
# Membership and annihilation of fixed vectors on the full closed graphs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

theorem null_fixed (s : Seed T) (d : Data T) (v : T.H) (h : Fixed T v) (a : Fin 2) :
    let A := (op T (T.Q a)).closure
    (v,0) ∈ A.graph ∧ (v,0) ∈ A.adjoint.graph := by
  let u : T.U.smooth := ⟨v,smooth_fixed h⟩
  have z := kills d u h a
  have q := LinearPMap.le_graph_of_le (op T (T.Q a)).le_closure (op_mem (T.Q a) u)
  have b := LinearPMap.le_graph_of_le (op T (-T.Qb a)).le_closure (op_mem (-T.Qb a) u)
  rw [z.1,Submodule.coe_zero] at q
  rw [LinearMap.neg_apply,z.2,neg_zero,Submodule.coe_zero] at b
  refine ⟨q,?_⟩
  rw [(domains s d a).2.2.2.2.1]
  exact b

#print axioms ChargeLift.null_fixed
end ChargeLift
