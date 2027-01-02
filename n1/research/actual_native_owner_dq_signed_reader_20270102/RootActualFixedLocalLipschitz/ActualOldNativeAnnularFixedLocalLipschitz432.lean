import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Set Filter
open scoped Topology ContDiff
namespace Step17Source.Occupied.Marked
noncomputable section
variable {A B:Type}[NormedAddCommGroup A][NormedSpace ℝ A]
  [NormedAddCommGroup B][NormedSpace ℝ B]
/-- Actual differentiability on the whole local ball, with derivative
bounded by its value at the center plus one via continuity, gives the
linear metric comparison required below. No inference of Lipschitz from
mere uniform continuity. -/
theorem actualOldNativeFixedLocalLipschitz432(f:A→B)(x:A)(h:ContDiffAt ℝ 1 f x):
    ∃r C:ℝ,0<r∧0≤C∧∀y:A,‖y-x‖<r→‖f y-f x‖≤C*‖y-x‖:=by
  have hD:ContinuousAt (fun y=>fderiv ℝ f y) x:=h.continuousAt_fderiv (by norm_num)
  obtain ⟨R,hR,hR0⟩:=Metric.continuousAt_iff.mp hD 1 (by norm_num)
  have hE:∀ᶠ y in 𝓝 x,ContDiffAt ℝ 1 f y:=h.eventually (by simp)
  obtain ⟨d,hd,hdE⟩:=Metric.eventually_nhds_iff.mp hE
  let r:=min R d
  let C:=‖fderiv ℝ f x‖+1
  refine ⟨r,C,lt_min hR hd,by unfold C;positivity,?_⟩
  intro y hy
  have hxB:x∈Metric.ball x r:=Metric.mem_ball_self (lt_min hR hd)
  have hyB:y∈Metric.ball x r:=by simpa [Metric.mem_ball,dist_eq_norm] using hy
  apply (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le (f':=fun y=>fderiv ℝ f y) ?_ ?_ hxB hyB
  · intro z hz
    have hzd:dist z x<d:=(Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
    exact ((hdE hzd).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  · intro z hz
    have hzR:dist z x<R:=(Metric.mem_ball.mp hz).trans_le (min_le_left _ _)
    have hh:=hR0 hzR
    rw [dist_eq_norm] at hh
    have htriangle:=norm_add_le (fderiv ℝ f z-fderiv ℝ f x) (fderiv ℝ f x)
    rw [sub_add_cancel] at htriangle
    unfold C
    linarith
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFixedLocalLipschitz432
