import XuGap.CyclicPair

/-!
# Index ordering of the two integrated derivatives
-/
noncomputable section
open scoped ComplexConjugate
namespace XuGap
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem stress_pair_order (T A : HookIdx → HookIdx → HookFn →ₗ[ℝ] M) (r : ℝ)
    (f : HookIdx → HookIdx → HookIdx → HookFn) :
    (∑ i, ∑ j, ∑ k,
       (hookSign i • T j k (hookD i (f i j k)) + r • hookSign k • A i j (hookD k (f i j k)))) =
      (∑ j, ∑ k, T j k (∑ i, hookSign i • hookD i (f i j k))) +
      r • (∑ i, ∑ j, A i j (∑ k, hookSign k • hookD k (f i j k))) := by
  simp only [Finset.sum_add_distrib,map_sum,map_smul,Finset.smul_sum]
  rw [hookSum_turn (fun i j k => hookSign i • T j k (hookD i (f i j k)))]

#print axioms XuGap.stress_pair_order

end XuGap
