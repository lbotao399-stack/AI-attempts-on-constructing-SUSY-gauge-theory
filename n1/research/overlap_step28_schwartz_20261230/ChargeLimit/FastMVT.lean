import ChargeLimit.FastShift
import ChargeLimit.FastSlope

/-! Differentiate the sum as the entire mesh moves. No estimates for
the number of sites appear in this step. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}

variable {d j m : ℕ} {K R : ℝ} {f : 𝓢(Points k,ℂ)} {u : Points k}

def motion (N : ℕ+) (a : ℝ) (f : 𝓢(Points k,ℂ)) (u : Points k) :
    Points k →L[ℝ] ℂ :=
  ∑ x : Fin k → Lattice N, (a:ℂ)^(4*k) • fderiv ℝ f (sample a x + u)

lemma motion_apply (N : ℕ+) (a : ℝ) (f : 𝓢(Points k,ℂ)) (u v : Points k) :
    motion N a f u v = offset N a (slope f v) u := by
  rw [motion,sum_apply]
  rfl

lemma motion_deriv (N : ℕ+) (a : ℝ) (f : 𝓢(Points k,ℂ)) (u : Points k) :
    HasFDerivAt (offset N a f) (motion N a f u) u := by
  exact HasFDerivAt.fun_sum (A:=fun x : Fin k → Lattice N =>
    fun y => (a:ℂ)^(4*k) * f (sample a x + y))
    (A':=fun x => (a:ℂ)^(4*k) • fderiv ℝ f (sample a x + u))
    (u:=Finset.univ) fun x _ =>
      (((f.differentiable (sample a x + u)).hasFDerivAt).comp u
        ((hasFDerivAt_id _).const_add (sample a x))).const_smul ((a:ℂ)^(4*k))

lemma scan_distance {C : ℝ} (hc : 0 ≤ C) (ha : 0 < a) (ha' : a ≤ 1) (hu : ‖u‖ ≤ R)
    (h : ∀ y : Points k, ‖y‖ ≤ R+2 → ∀ v : Points k,
      ‖offset N a (slope f v) y‖ ≤ C*‖v‖)
    (w : Points k) (hw : w ∈ cell a 0) :
    ‖offset N a f (u+w) - offset N a f u‖ ≤ C*(2*a) := by
  have he : ‖w‖ ≤ 2*a := by simpa only [dist_zero_right] using cell_dist ha hw
  have hd (y : Points k) (hy : y ∈ Metric.closedBall 0 (R+2)) : ‖motion N a f y‖ ≤ C := by
    rw [Metric.mem_closedBall,dist_zero_right] at hy
    exact ContinuousLinearMap.opNorm_le_bound _ hc fun v => by rw [motion_apply]; exact h y hy v
  have h₁ : u ∈ Metric.closedBall 0 (R+2) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith
  have h₂ : u+w ∈ Metric.closedBall 0 (R+2) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith [norm_add_le u w]
  refine ((convex_closedBall (0:Points k) (R+2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ => (motion_deriv N a f y).hasFDerivWithinAt) hd h₁ h₂).trans ?_
  rw [add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left he hc

end ChargeLimit.Cubes
