import ChargeLimit.ChartFree
import ChargeLimit.ChartFlat

/-! Volume independent coercivity on the exact constrained directions throughout the small chart. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

def C := 6 * L.B

lemma B_pos : 0 < L.B := lt_of_lt_of_le one_pos L.large
lemma C_large : 1 ≤ L.C := by unfold C; linarith [L.large]
lemma C_pos : 0 < L.C := lt_of_lt_of_le one_pos L.C_large

theorem lower (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (hy : Free Y) :
    sq Y ≤ 128 * hessian (action c s) X Y Y := by
  have h := (abs_le.mp (L.drift hs hx Y)).1
  rw [flat L.valid,diag] at h
  linarith [hy.gap,nonneg Y]

theorem upper (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (Y Z : Field N) :
    2 * |hessian (action c s) X Y Z| ≤ L.C * (sq Y + sq Z) := by
  rw [(L.ready hs hx).second]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  calc
    _ ≤ L.B * ((∑ p ∈ faces N, ‖here p Y‖^2) + ∑ p ∈ faces N, ‖here p Z‖^2) := by
      rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      have h := L.cap (window_le p hs hx) (here p Y) (here p Z)
      linarith [mul_nonneg L.B_pos.le (sq_nonneg (‖here p Y‖ - ‖here p Z‖))]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (add_le_add (incidence Y) (incidence Z)) L.B_pos.le
      unfold C
      linarith

theorem coercive (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (hy : Free Y) :
    sq Y / 128 ≤ diag (action c s) X Y ∧ diag (action c s) X Y ≤ L.C * sq Y := by
  unfold diag
  constructor
  · linarith [L.lower hs hx hy]
  linarith [L.upper hs hx Y Y,le_abs_self (hessian (action c s) X Y Y)]

end Bounds

end ChargeLimit.Chart
