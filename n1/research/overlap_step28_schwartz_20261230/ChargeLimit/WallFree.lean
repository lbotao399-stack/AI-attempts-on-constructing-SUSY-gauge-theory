import ChargeLimit.WallGap

/-! Diagonal conjugation of the projected Hessian in the one-dimensional coordinate array. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}

lemma project_apply (Y : Chart.Field N) (i : I N) : project N Y i = Y (idx N i) := rfl

lemma embed_mul (W : Chart.Field N) (u : Flat N) :
    W * embed N u = embed N (project N W * u) := by
  funext x
  by_cases hx : x.1 ∈ range (TreeHaar.reserved N)
  · rw [Pi.mul_apply,free _ _ hx,free _ _ hx,mul_zero]
  obtain ⟨i,rfl⟩ := FreeHessian.complete x hx
  rw [Pi.mul_apply,embedded,embedded]
  rfl

lemma free_norm (W : Chart.Field N) (v : Flat N) :
    Chart.sq (W * embed N v) = ∑ i, metric W i * v i ^ 2 := by
  rw [embed_mul,embed_sq]
  simp only [Pi.mul_apply,project_apply,metric,mul_pow]

theorem free_gap (L : Bounds c) (hw : Slow (tolerance L) W) (hx : ‖X‖ ≤ L.radius) (v : Flat N) :
    (∑ i, metric W i * v i ^ 2) ≤
      256 * hessian (action c 0) X (embed N (metric W * v)) (embed N v) := by
  have hy : Chart.Free (W * embed N v) := fun x h => by rw [Pi.mul_apply,free _ _ h,mul_zero]
  have hh := weighted_gap L hw hx hy
  have hl : W * (W * embed N v) = embed N (metric W * v) := by
    rw [← mul_assoc,embed_mul]
    exact congrArg (fun w => embed N (w*v)) (funext fun i => (sq _).symm)
  have hr : W⁻¹ * (W * embed N v) = embed N v := by
    funext x
    simp only [Pi.mul_apply,Pi.inv_apply,inv_mul_cancel_left₀ (hw.pos x).ne']
  rwa [free_norm,hl,hr] at hh

end ChargeLimit.BoxLaw
