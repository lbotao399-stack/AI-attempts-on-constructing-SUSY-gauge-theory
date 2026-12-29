import XuGap.ActualOriginalFrameAnalyticBranch
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
namespace XuGap
noncomputable section
open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
/-- Primary (9.12) cap on actual scaled mean-zero Fα gives the
quarter contraction of the literal iteration x−F(x,A), via the
convex same-root chart. The derivative is not a fitted map. -/
theorem actualOriginalFrameDerivativeContraction
    (F : E → E) (D : E → E →L[ℂ] E) (r : ℝ)
    (hDer : ∀ x : E, ‖x‖≤r → HasFDerivAt F (D x) x)
    (hCap : ∀ x : E, ‖x‖≤r → ‖ContinuousLinearMap.id ℂ E-D x‖≤1/4)
    (x y : E) (hx : ‖x‖≤r) (hy : ‖y‖≤r) :
    ‖(x-F x)-(y-F y)‖ ≤ (1/4:ℝ)*‖x-y‖ := by
  let S:=Metric.closedBall (0:E) r
  have hs : Convex ℝ S:=convex_closedBall _ _
  have hm (z:E) : z∈S ↔ ‖z‖≤r := by simp [S,dist_zero_right]
  have hT (z:E)(hz:z∈S) : HasFDerivWithinAt (fun w=>w-F w)
      (ContinuousLinearMap.id ℂ E-D z) S z:=
    ((hasFDerivAt_id z).sub (hDer z ((hm z).1 hz))).hasFDerivWithinAt
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hT
    (fun z hz=>hCap z ((hm z).1 hz)) hs ((hm y).2 hy) ((hm x).2 hx)
#print axioms actualOriginalFrameDerivativeContraction
end
end XuGap
