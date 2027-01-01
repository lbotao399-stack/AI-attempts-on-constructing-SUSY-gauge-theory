import ChargeLimit.StationJacobian
import ChargeLimit.StationSmooth

/-! Analyticity of the classical stationary section, and smoothness of the cutoff-corrected one, by the local inverse theorem. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

open scoped ContDiff
variable {m : WithTop ENat} {V : Field N} {A : Tree.Links N}

lemma equation_smooth (hm : m+1 ≤ m) (hx : ContDiffAt ℝ m (action c s) X) :
    ContDiffAt ℝ m (equations c s) X :=
  (boundaryMap N).contDiff.contDiffAt.add
    ((rows N).contDiff.contDiffAt.comp X (hx.fderiv_right hm))

theorem transfer (hs : |s| ≤ L.radius) (hv : ‖V‖ < L.margin)
    (hm : m + 1 ≤ m) (hn : m ≠ 0) (ha : ContDiffAt ℝ m (action c s) (L.actual s V)) :
    ContDiffAt ℝ m (L.actual s) V := by
  have hf := equation_smooth hm ha
  have hd := L.jacobian_at hs (L.actual_le hs hv.le)
  have h := hf.to_localInverse hd hn
  rw [L.solves hs hv.le] at h
  apply (h.comp V (boundaryMap N).contDiff.contDiffAt).congr_of_eventuallyEq
  have ht := (L.continuity hs hv).eventually
    (hf.hasStrictFDerivAt' hd hn).eventually_left_inverse
  filter_upwards [ht,L.nearby hv] with W hw hW
  rw [Function.comp_apply,← L.solves hs hW]
  exact hw.symm

theorem analytic (hv : ‖V‖ < L.margin) : ContDiffAt ℝ ω (L.actual 0) V :=
  L.transfer L.zero_le hv (by simp) (by simp) (analytic_action c N).contDiffAt

theorem smooth_actual (hs : |s| ≤ L.radius) (hv : ‖V‖ < L.margin) :
    ContDiffAt ℝ ∞ (L.actual s) V :=
  L.transfer hs hv (by simp) (by simp) (L.weighted hs (L.actual_le hs hv.le))

theorem analytic_lift (ha : ‖A‖ < L.margin) : ContDiffAt ℝ ω (L.lift 0) A :=
  (L.analytic ((seed_le A).trans_lt ha)).comp A (seed N).toContinuousLinearMap.contDiff.contDiffAt

theorem smooth_lift (hs : |s| ≤ L.radius) (ha : ‖A‖ < L.margin) :
    ContDiffAt ℝ ∞ (L.lift s) A :=
  (L.smooth_actual hs ((seed_le A).trans_lt ha)).comp A
    (seed N).toContinuousLinearMap.contDiff.contDiffAt

end Bounds

end ChargeLimit.Chart
