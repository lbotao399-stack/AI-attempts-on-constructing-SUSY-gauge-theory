import XuGap.CartesianSlots
import XuGap.HookWeight

/-!
# Pairing triple tensors with smooth real hook tests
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


def hookContract (f : HookIdx → HookIdx → HookIdx → HookFn) : Tensor3 V →ₗ[ℂ] Y where
  toFun A := ∑ i, ∑ j, ∑ k, Q (cartesianLinear i j k A) (f i j k)
  map_add' A B := by
    simp only [map_add,LinearMap.add_apply,Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [map_smul,LinearMap.smul_apply,Finset.smul_sum,RingHom.id_apply]

theorem hookContract_apply (f : HookIdx → HookIdx → HookIdx → HookFn) :
    hookContract Q f D = ∑ i, ∑ j, ∑ k, Q (cartesian D i j k) (f i j k) := rfl

theorem hookContract_weight (f : HookIdx → HookIdx → HookIdx → HookFn) :
    hookContract Q (weightedHook f) D =
      ∑ i, ∑ j, ∑ k, tensorWeight i j k • Q (cartesian D i j k) (f i j k) := by
  simp only [hookContract_apply,weightedHook,map_smul]

theorem hookContract_swap (h : IsHook f) :
    hookContract Q f (swapFirst D) = -hookContract Q f D := by
  simp only [hookContract_apply,cartesian_swap]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [h.1 j i k,map_neg]

#print axioms XuGap.hookContract_apply
#print axioms XuGap.hookContract_weight
#print axioms XuGap.hookContract_swap

end XuGap
