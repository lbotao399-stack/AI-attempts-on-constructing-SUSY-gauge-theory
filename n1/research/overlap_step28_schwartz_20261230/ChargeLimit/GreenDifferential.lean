import ChargeLimit.GreenResponse

/-! Differentiating the genuine nonlinear stationary branch without differentiating the clipping operation. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

open Asymptotics
variable {V W : Field N}

lemma error_identity (hs : |s| ≤ L.radius) (hv : ‖V‖ ≤ L.margin) (hw : ‖W‖ ≤ L.margin) :
    (-L.green hs (L.actual_le hs hv))
        (grad c s (L.actual s W) - grad c s (L.actual s V) -
          block c s (L.actual s V) (L.actual s W - L.actual s V)) =
      L.actual s W - L.actual s V - L.response hs (L.actual_le hs hv) (W-V) := by
  have he := (L.solve_free hs (L.room hw)).sub (L.solve_free hs (L.room hv))
  have ha : L.actual s W - L.actual s V = W - V + (L.solve s W - L.solve s V) := by
    rw [actual,actual,add_sub_add_comm]
  rw [L.euler hs hw,L.euler hs hv,sub_zero,zero_sub,neg_apply,
    map_neg,neg_neg,ha,response_apply,map_add,map_add,L.left hs (L.actual_le hs hv) he]
  abel

theorem differential (hs : |s| ≤ L.radius) (hv : ‖V‖ < L.margin) :
    HasFDerivAt (L.actual s) (L.response hs (L.actual_le hs hv.le)) V := by
  have ha := L.actual_le hs hv.le
  have hf := (L.ready hs ha).derivative
  have he := (hf.isLittleO.comp_tendsto (L.continuity hs hv)).trans_isBigO (L.increments hs hv)
  have hh := ((-L.green hs ha).isBigO_comp _ _).trans_isLittleO he
  rw [hasFDerivAt_iff_isLittleO]
  exact hh.congr' ((L.nearby hv).mono fun _ hw => L.error_identity hs hv.le hw) EventuallyEq.rfl

theorem lift_derivative (hs : |s| ≤ L.radius) {A : Tree.Links N} (ha : ‖A‖ < L.margin) :
    HasFDerivAt (L.lift s) (L.response hs (L.lift_le hs ha.le) ∘L (seed N).toContinuousLinearMap) A :=
  (L.differential hs ((seed_le A).trans_lt ha)).comp A
    (seed N).toContinuousLinearMap.hasFDerivAt

end Bounds

end ChargeLimit.Chart
