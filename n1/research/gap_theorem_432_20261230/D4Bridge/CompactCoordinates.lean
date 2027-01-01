import LocalBounds.Hook
import XuGap.HookDerivative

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

theorem chart_compact {f : Hook.S} (hf : HasCompactSupport f.val) :
    HasCompactSupport (toChartTest f).val :=
  hf.comp_homeomorph coordinates.toHomeomorph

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

end XuGap.NativeSchwartz
