import D4Bridge.CompactCoordinates

/-! Raising all three test indices and including the overall minus sign
preserves hook symmetry, cyclic cancellation and vanishing trace. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000



def signedTests (f : Transpose.Array3 HookFn) : Hook.Tensor :=
  fun i j k => tensorWeight i j k • toHookTest (f i j k)

theorem signed_skew {f : Transpose.Array3 HookFn} (h : IsHook f) :
    Hook.alt (signedTests f) = signedTests f := by
  funext i j k
  simp only [Hook.alt,signedTests]
  rw [h.1 j i k,map_neg,
    show tensorWeight j i k = tensorWeight i j k by unfold tensorWeight; ring]
  module

theorem signed_cycle {f : Transpose.Array3 HookFn} (h : IsHook f) (i j k : Fin 4) :
    signedTests f i j k + signedTests f j k i + signedTests f k i j = 0 := by
  simp only [signedTests,
    show tensorWeight j k i = tensorWeight i j k by unfold tensorWeight; ring,
    show tensorWeight k i j = tensorWeight i j k by unfold tensorWeight; ring,
    ← smul_add,← map_add,h.2.1,map_zero,smul_zero]

theorem signed_trace_zero {f : Transpose.Array3 HookFn} (h : IsHook f) (j : Fin 4) :
    Hook.tr (signedTests f) j = 0 := by
  have w (i : Fin 4) : tensorWeight i j i = -hookSign j := by
    rw [tensorWeight,mul_comm (hookSign i) (hookSign j),mul_assoc,hookSign_sq,mul_one]
  change ∑ i, hookSign i • tensorWeight i j i • toHookTest (f i j i) = 0
  simp only [w,smul_comm (hookSign _) (-hookSign j),← Finset.smul_sum,
    ← map_smul,← map_sum,h.2.2,map_zero,smul_zero]

theorem signed_project {f : Transpose.Array3 HookFn} (h : IsHook f) :
    Hook.project (signedTests f) = signedTests f := by
  funext i j k
  simp only [Hook.project,signed_skew h,signed_trace_zero h,signed_cycle h,
    smul_zero,sub_zero]

#print axioms XuGap.NativeSchwartz.signedTests
#print axioms XuGap.NativeSchwartz.signed_skew
#print axioms XuGap.NativeSchwartz.signed_cycle
#print axioms XuGap.NativeSchwartz.signed_trace_zero
#print axioms XuGap.NativeSchwartz.signed_project
end XuGap.NativeSchwartz
