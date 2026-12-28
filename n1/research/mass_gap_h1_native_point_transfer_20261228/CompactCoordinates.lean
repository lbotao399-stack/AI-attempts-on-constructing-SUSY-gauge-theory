import D4Bridge.NativeProjection

/-! The coordinate models use the same four real coordinates. Transfer test
functions before comparing the two linear projections. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ContDiff ENat

def toChartTest : Hook.S →ₗ[ℝ] HookFn where
  toFun f := ⟨fun x => f.val (coordinates x),
    (show ContDiff ℝ ∞ f.val from (show ↥Hook.smooth from f).property).comp
      coordinates.contDiff⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def toHookTest : HookFn →ₗ[ℝ] Hook.S where
  toFun f := Hook.mk (fun x => f.val (coordinates.symm x))
    ((hook_smooth f).comp coordinates.symm.contDiff)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem chart_hook_inverse (f : HookFn) : toChartTest (toHookTest f) = f := rfl

theorem hook_chart_inverse (f : Hook.S) : toHookTest (toChartTest f) = f := rfl

theorem chart_compact {f : Hook.S} (hf : HasCompactSupport f.val) :
    HasCompactSupport (toChartTest f).val :=
  hf.comp_homeomorph coordinates.toHomeomorph

theorem hook_compact {f : HookFn} (hf : HasCompactSupport f.val) :
    HasCompactSupport (toHookTest f).val :=
  hf.comp_homeomorph coordinates.symm.toHomeomorph

theorem chart_D (i : Fin 4) (f : Hook.S) :
    toChartTest (Hook.D i f) = hookD i (toChartTest f) := by
  apply Subtype.ext
  funext x
  have h : ContDiff ℝ ∞ f.val := (show ↥Hook.smooth from f).property
  change fderiv ℝ f.val (coordinates x) (Hook.e i) =
    fderiv ℝ (f.val ∘ coordinates) x (hookUnit i)
  rw [fderiv_comp x (h.differentiable (by simp) (coordinates x))
    (coordinates.differentiable x),coordinates.fderiv]
  rfl

#print axioms XuGap.NativeSchwartz.toChartTest
#print axioms XuGap.NativeSchwartz.toHookTest
#print axioms XuGap.NativeSchwartz.chart_hook_inverse
#print axioms XuGap.NativeSchwartz.hook_chart_inverse
#print axioms XuGap.NativeSchwartz.chart_compact
#print axioms XuGap.NativeSchwartz.hook_compact
#print axioms XuGap.NativeSchwartz.chart_D
end XuGap.NativeSchwartz
