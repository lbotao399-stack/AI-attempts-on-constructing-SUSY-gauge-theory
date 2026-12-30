import QlGraph
import QlAdjoint
import QlContinuous

/-!
# Commutation with the true adjoint follows from graph invariance of the adjoint lift
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

theorem adjoint_reduces (s : Seed T) {A : Module.End ℂ T.U.smooth} (b : (op T A).IsClosable)
    {B : T.H →L[ℂ] T.H} (m : Reduces T B.adjoint (op T A)) :
    Reduces T B (op T A).closure.adjoint := by
  rw [adj_closure _ (op_dense s A) b]
  intro v w h
  rw [adj_graph _ (op_dense s A)] at h ⊢
  rintro ⟨x,y⟩ g
  change ⟪B w,x⟫_ℂ = ⟪B v,y⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_right]
  exact h _ (m x y g)

#print axioms ChargeLift.adjoint_reduces
end ChargeLift
