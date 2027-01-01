import ChargeLimit.StressWeight

/-! The Schur score covariance is order one with exponential separation uniformly in the period and inverse coupling. -/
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

def covarianceCap (q K M : ℝ) := 1024 * amplitude q K M * LocalResponse.total q 0

theorem Region.score_covariance (R : Region L r β) (h : Rate L p q) (g : Core q K)
    (m : TileBound M) (oy : Optimal Y) (oz : Optimal Z)
    (hy : Damped q K x Y) (hz : Damped q K y Z) :
    |covariance r (potential β) (score β Y) (score β Z)| ≤
      covarianceCap q K M * p ^ steps x y := by
  have he := R.mixed (h.slow x y) (R.score_smooth Y) (R.score_smooth Z)
  rw [factor_inv] at he
  have ha := R.weighted h g m oy hy y
  have hb := R.weighted h g m oz hz x
  rw [LocalResponse.comm y x] at hb
  have hd := he.trans (add_le_add ha hb)
  have hp := R.beta
  have hn := h.pos
  have hi := amplitude_nn q K M
  have ht := LocalResponse.total_nonneg g.pos.le 0
  have ht' : (p ^ steps x y)^2 ≤ p ^ steps x y := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one h.pos.le h.lt.le (by omega)
  apply le_of_mul_le_mul_left _ (show 0 < 2*(β/1024) by positivity)
  refine hd.trans ?_
  unfold covarianceCap
  linarith only [mul_le_mul_of_nonneg_left ht'
    (show 0 ≤ β * amplitude q K M * LocalResponse.total q 0 by positivity)]

def response (r β : ℝ) (Y Z : Chart.Field N) :=
  avg r β (stiffness β Y Z) - covariance r (potential β) (score β Y) (score β Z)

def correctionCap (p q K M : ℝ) := driftCap p q K M + covarianceCap q K M

theorem Region.response (R : Region L r β) (h : Rate L p q) (g : Core q K) (m : TileBound M)
    (oy : Optimal Y) (oz : Optimal Z) (hy : Damped q K x Y) (hz : Damped q K y Z) :
    |BoxLaw.response r β Y Z - β * hessian wilson 0 Y Z| ≤
      correctionCap p q K M * p ^ steps x y := by
  rw [BoxLaw.response,sub_right_comm,correctionCap,add_mul]
  exact (abs_sub _ _).trans (add_le_add (R.stiff_bound h g m hy hz)
    (R.score_covariance h g m oy oz hy hz))

end ChargeLimit.BoxLaw
