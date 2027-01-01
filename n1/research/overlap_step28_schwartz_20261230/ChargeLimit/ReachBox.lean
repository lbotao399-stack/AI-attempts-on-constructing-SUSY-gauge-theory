import ChargeLimit.ReachPoint
import ChargeLimit.VertexEstimates

/-! Exponential localization through the restriction to a plaquette incident to the observation link. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalResponse

open Chart (Near Index Bounds)
variable {N : ℕ+} {c : SU2 → ℝ} {n d : ℕ} {x y z : Index N} {p q r : ℝ}
open Haar (Edge straight)
open Chart (seed unit encode)
open FreeHessian (I idx inverse)
variable {D M K : ℝ}
open Force (visits Face)
open FreeHessian (readL)
variable {X : Chart.Field N} {f : Face N}

lemma neighbor (hq : 0 < q) (hq' : q < 1) (h : Near 1 y z) :
    q ^ steps x y ≤ q ^ steps x z / q := by
  rw [le_div_iff₀ hq,← pow_succ]
  exact pow_le_pow_of_le_one hq.le hq'.le (steps_le ((near x y).add h))

lemma Damped.read (h : Damped q K x X) (hq : 0 < q) (hq' : q < 1) (hk : 0 ≤ K)
    (hv : visits f y.1) :
    ‖readL f X‖ ≤ K/q * q ^ steps x y := by
  have hs : 0 ≤ K / q * q ^ steps x y := by positivity
  refine (pi_norm_le_iff_of_nonneg hs).mpr fun j =>
    (pi_norm_le_iff_of_nonneg hs).mpr fun a => ?_
  rw [Real.norm_eq_abs]
  let z : Index N := (Chart.slot f j,a)
  have he : Near 1 z y := Chart.together (Chart.hit f j) hv
  exact (h z).trans ((mul_le_mul_of_nonneg_left (neighbor (x:=x) hq hq' he) hk).trans_eq
    (by ring))

end ChargeLimit.LocalResponse
