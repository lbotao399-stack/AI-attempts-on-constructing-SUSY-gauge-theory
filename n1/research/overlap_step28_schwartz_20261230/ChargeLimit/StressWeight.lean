import ChargeLimit.StressVariance

/-! Uniform summation of the reciprocal-weight Dirichlet cost. -/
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
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}

lemma Region.cost_sum (R : Region L r β) (W Y : Chart.Field N) :
    avg r β (Brascamp.Mesh.cost (metric W) (score β Y)) =
    ∑ i, metric W i * avg r β (fun u => (partialAt (score β Y) i u)^2) := by
  unfold Brascamp.Mesh.cost
  rw [R.finite_sum Finset.univ
    (g:=fun i u => metric W i * (partialAt (score β Y) i u)^2)
    (fun i _ u hu => continuousAt_const.mul (R.grad_regular Y i u hu))]
  simp only [avg_scale]

theorem Region.weighted (R : Region L r β) (h : Rate L p q) (g : Core q K)
    (m : TileBound M) (o : Optimal Y) (hy : Damped q K x Y) (y : Index N) :
    avg r β (Brascamp.Mesh.cost (metric (factor p x y)) (score β Y)) ≤
      β * amplitude q K M * (p ^ steps x y)^2 * LocalResponse.total q 0 := by
  have hb := R.beta
  have ha := amplitude_nn q K M
  rw [R.cost_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left (LocalResponse.row g.pos.le g.lt x (idx N))
    (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (R.variance g m o hy i)
    ((h.slow x y).metric_pos i).le).trans ?_
  rw [metric]
  linarith only [mul_le_mul_of_nonneg_left (h.damp g.pos x y (idx N i)) (mul_nonneg hb.le ha)]

end ChargeLimit.BoxLaw
