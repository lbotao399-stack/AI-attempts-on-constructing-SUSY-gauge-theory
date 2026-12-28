import XuGap.HookContraction

/-!
# The fully antisymmetric term pairs to zero by the cyclic constraint
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Module ℂ Y] [IsScalarTower ℝ ℂ Y]
    (Q : V →ₗ[ℂ] HookFn →ₗ[ℝ] Y)
    {f : HookIdx → HookIdx → HookIdx → HookFn}
    (D : Tensor3 V)


theorem hookSum_turn {M : Type*} [AddCommMonoid M] (T : HookIdx → HookIdx → HookIdx → M) :
    (∑ i, ∑ j, ∑ k, T i j k) = ∑ i, ∑ j, ∑ k, T k i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem hookSum_back {M : Type*} [AddCommMonoid M] (T : HookIdx → HookIdx → HookIdx → M) :
    (∑ i, ∑ j, ∑ k, T i j k) = ∑ i, ∑ j, ∑ k, T j k i :=
  (hookSum_turn (fun i j k => T j k i)).symm

theorem hookContract_cycle (h : IsHook f) :
    hookContract Q f (D + hookCycle D + hookCycle (hookCycle D)) = 0 := by
  simp only [map_add,hookContract_apply,cartesian_cycle]
  rw [hookSum_turn (fun i j k => Q (cartesian D j k i) (f i j k)),
    hookSum_back (fun i j k => Q (cartesian D k i j) (f i j k))]
  simp only [← Finset.sum_add_distrib,← map_add]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  rw [add_right_comm,h.2.1,map_zero]

#print axioms XuGap.hookSum_turn
#print axioms XuGap.hookSum_back
#print axioms XuGap.hookContract_cycle

end XuGap
