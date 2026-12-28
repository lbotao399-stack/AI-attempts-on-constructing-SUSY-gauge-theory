import XuGap.HookObservable

/-!
# Raising the three indices preserves the hook test subspace
-/
noncomputable section
open scoped ComplexConjugate
namespace XuGap
variable {M : Type*} [AddCommGroup M] [Module ℝ M]
    {f : HookIdx → HookIdx → HookIdx → M}

def weightedHook (f : HookIdx → HookIdx → HookIdx → M)
    (i j k : HookIdx) := tensorWeight i j k • f i j k

theorem IsHook.weighted (h : IsHook f) : IsHook (weightedHook f) := by
  have h₁ (i j k) : tensorWeight i j k = tensorWeight j i k := by
    unfold tensorWeight
    ring
  have h₂ (i j k) : tensorWeight i j k = tensorWeight j k i := by
    unfold tensorWeight
    ring
  refine ⟨fun i j k => ?_,fun i j k => ?_,fun j => ?_⟩
  · rw [weightedHook,weightedHook,h.1 i j k,h₁ i j k,smul_neg]
  · rw [weightedHook,weightedHook,weightedHook,← h₂ j k i,← h₂ i j k,
      ← smul_add,← smul_add,h.2.1,smul_zero]
  · have e (i : HookIdx) : tensorWeight i j i = -hookSign j := by
      unfold tensorWeight
      rw [mul_right_comm,hookSign_sq,one_mul]
    simp only [weightedHook,e,smul_comm (hookSign _) (-hookSign j),← Finset.smul_sum,
      h.2.2 j,smul_zero]

#print axioms XuGap.IsHook.weighted

end XuGap
