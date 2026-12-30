import OddDense
import WkConj
import VacuumReduced

/-!
# Extending an equality of local matrix elements by duality
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

theorem reflected (c : VacuumBalance.Core T) (V : T.L) (h : Test) :
    IsAdj (T := T) (T.field V h) (T.field (T.star V) (Deriv.cj h)) :=
  c.field_star _ _ _ (Deriv.cj_apply h)

theorem extend (d : OddLocal.Cyclic T) {A B : Module.End ℂ T.U.smooth}
    (a : ∃ A', IsAdj (T := T) A A') (b : ∃ B', IsAdj (T := T) B B')
    (e : ∀ v ∈ T.localVectors, ∀ w ∈ T.localVectors,
      ⟪(w : T.H),(A v : T.H)⟫_ℂ = ⟪(w : T.H),(B v : T.H)⟫_ℂ) :
    A = B := by
  obtain ⟨A',i⟩ := a
  obtain ⟨B',j⟩ := b
  apply sub_eq_zero.mp
  refine OddLocal.extend_zero d (A - B) _ (i.sub j) ?_
  intro v hv
  apply OddLocal.total d
  intro w hw
  rw [← inner_conj_symm, LinearMap.sub_apply, Submodule.coe_sub,inner_sub_right,
    e v hv w hw,sub_self,map_zero]

#print axioms WeakWard.reflected
#print axioms WeakWard.extend
end WeakWard
