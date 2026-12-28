import XuGap.HookContraction
import XuGap.PauliMetric

/-!
# The spin metric term pairs to zero by the signed trace constraint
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


theorem hookContract_trace (v : SpinSlot → V) (h : IsHook f) :
    hookContract Q f (spinInsertion v) = 0 := by
  rw [hookContract_apply,Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hx (i : HookIdx) :
      (∑ k, Q (cartesian (spinInsertion v) i j k) (f i j k)) =
        (1/2:ℂ) • Q (pauliRead j v) (hookSign i • f i j i) := by
    rw [Finset.sum_eq_single i]
    · rw [spinInsertion_read,hookMetric,if_pos rfl,
        show (hookSign i:ℂ) / 2 = 1/2 * (hookSign i:ℂ) by ring,
        mul_smul,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
        map_smul]
      exact congrArg (fun w : Y => (1/2:ℂ) • w)
        (IsScalarTower.algebraMap_smul ℂ (hookSign i) (Q (pauliRead j v) (f i j i)))
    · intro k _ hk
      simp [spinInsertion_read,hookMetric,Ne.symm hk]
    · simp
  simp only [hx,← Finset.smul_sum,← map_sum,h.2.2 j,map_zero,smul_zero]

#print axioms XuGap.hookContract_trace

end XuGap
