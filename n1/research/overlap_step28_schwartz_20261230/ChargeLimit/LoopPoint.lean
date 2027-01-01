import ChargeLimit.LoopFine

/-! The chart expression at the actual global optimum agrees with the Wilson one-loop potential. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FreeHessian

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart (Field Index Near mask unit hessian action diag line block massRow farRow far)
open Asymptotic.Gaussian (Axis basis matrix determinant)
open Fluctuation (energy center)
open LocalHaar (put)

variable {i j : I N} (L : Bounds c)

open Chart (Box sq link field slot)
open Force (Face faces visits)
open scoped ContDiff
variable {X Y Z : Chart.Field N} {p : Face N} {u v : U N} {t : ℝ}

open LogDet (speed)
variable {M : ℝ}

open TraceBound (rows cols)

variable {P : ℝ}

open Chart.Coordinates (classical data)
open Fluctuation (gaugeLoop gaugeForm)

lemma loop_at (hx : ‖X‖ ≤ L.radius) (he : Chart.field X = fill V (center V)) :
    gaugeLoop c V = jointCost c X := by
  have hc (p : Face N) : 0 < c (Force.loop p (Chart.field X)) := L.positive L.zero_le hx p
  rw [gaugeLoop,← shift_eq he,Fluctuation.amplitude,mul_one,Laplace.prefactor,← he,
    Laplace.weight_eq 0 L.valid,zero_mul,Real.exp_zero,one_mul,
    Real.log_prod (f:=fun p => c (Force.loop p (Chart.field X))) (fun p _ => (hc p).ne'),
    jointCost,eval_slope,sub_eq_add_neg,← Finset.sum_neg_distrib]
  rfl

variable {L : Bounds c} (T : Control L)

lemma loop_value (hv : linkSq chord V < T.radius) :
    gaugeLoop c V = jointCost c (L.lift 0 (data V)) :=
  loop_at L (L.lift_le L.zero_le (T.input hv)) (Fluctuation.identify T hv).symm

lemma loop_zero (L : Bounds c) (N : ℕ+) :
    gaugeLoop c (1:GaugeField N) = jointCost c (0:Chart.Field N) := by
  apply loop_at L L.origin
  rw [Chart.field_zero,Fluctuation.unit]

end ChargeLimit.FreeHessian
