import ChargeLimit.StationAnalytic

/-! The stationary value has the original force and a Schur-complement Hessian on the space of boundary data. -/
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
variable {V : Field N}

def value (s : ℝ) (V : Field N) := action c s (L.actual s V)

lemma near (hv : ‖V‖ < L.margin) : ∀ᶠ W in 𝓝 V, ‖W‖ < L.margin :=
  continuous_norm.continuousAt.eventually (gt_mem_nhds hv)

theorem envelope (hs : |s| ≤ L.radius) (hv : ‖V‖ < L.margin) :
    HasFDerivAt (L.value s) (fderiv ℝ (action c s) (L.actual s V)) V := by
  have ha := ((L.ready hs (L.actual_le hs hv.le)).smooth.differentiableAt (by norm_num)).hasFDerivAt
  have he := ha.comp V (L.differential hs hv)
  have hd : (fderiv ℝ (action c s) (L.actual s V)).comp (L.response hs (L.actual_le hs hv.le)) =
      fderiv ℝ (action c s) (L.actual s V) := by
    apply ContinuousLinearMap.ext
    intro Y
    have h := grad_eq_zero.mp (L.euler hs hv.le) _ (L.response_free hs (L.actual_le hs hv.le) Y)
    rw [map_sub,sub_eq_zero] at h
    exact h
  rw [hd] at he
  exact he

theorem envelope_second (hs : |s| ≤ L.radius) (hv : ‖V‖ < L.margin) :
    HasFDerivAt (fderiv ℝ (L.value s))
      (hessian (action c s) (L.actual s V) ∘L L.response hs (L.actual_le hs hv.le)) V := by
  have hh := ((one (L.ready hs (L.actual_le hs hv.le)).smooth).differentiableAt one_ne_zero).hasFDerivAt
  apply (hh.comp V (L.differential hs hv)).congr_of_eventuallyEq
  exact (L.near hv).mono fun _ hw => (L.envelope hs hw).fderiv

theorem schur (hs : |s| ≤ L.radius) (hv : ‖V‖ < L.margin) (Y Z : Field N) :
    hessian (L.value s) V Y Z =
      hessian (action c s) (L.actual s V)
        (L.response hs (L.actual_le hs hv.le) Y) (L.response hs (L.actual_le hs hv.le) Z) := by
  have hd := L.orthogonal hs (L.actual_le hs hv.le) Y (L.response_free hs (L.actual_le hs hv.le) Z)
  rw [map_sub,sub_eq_zero] at hd
  rw [hessian,(L.envelope_second hs hv).fderiv,hd]
  rfl

lemma smooth_value (hs : |s| ≤ L.radius) (hv : ‖V‖ < L.margin) :
    ContDiffAt ℝ ∞ (L.value s) V :=
  (L.weighted hs (L.actual_le hs hv.le)).comp V (L.smooth_actual hs hv)

lemma analytic_value (hv : ‖V‖ < L.margin) :
    ContDiffAt ℝ ω (L.value 0) V :=
  (analytic_action c N).contDiffAt.comp V (L.analytic hv)

end Bounds

end ChargeLimit.Chart
