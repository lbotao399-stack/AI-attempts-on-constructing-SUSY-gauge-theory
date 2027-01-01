import ChargeLimit.FlatPressure.Residual

/-! A single length L controls the log error by volume over L whenever the period and the cube root of beta are large enough. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatPressure

open Bulk (count Estimates tilt charge barrier)
open FlatDet (above below tax reference vacuum)
open MassBound (partition marginal)
open Minor (fermionic bosonic)
variable {N L : ℕ+} {β r m x y u d a b s K : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}

lemma charge_bound (H : Estimates c) (hn : L.val ≤ N.val) (hb : (L.val:ℝ)^3 ≤ β) :
    charge H N β ≤ (factor H+24) * count N * (β/(L.val:ℝ)^3) := by
  have he := le_mul_of_one_le_right (mul_nonneg (factor_nn H) (Bulk.Vpos N).le) (slack hb)
  change factor H * count N + 6 * Real.log β ≤ _
  linarith only [he,residual_log hn hb]

def constant (H : Estimates c) := 10^21 * (120 + 1920 * (factor H + 24))

lemma constant_pos (H : Estimates c) : 0 < constant H := by
  have he := factor_nn H
  unfold constant
  positivity

lemma as_limit (H : Estimates c) (N L : ℕ+) (β : ℝ) :
    allowance H N L β =
      10^21 * (120 * (count N:ℝ) / L.val) + slope L β * charge H N β := by
  unfold allowance FlatDet.cost slope coefficient
  ring

theorem rate (H : Estimates c) (hn : L.val ≤ N.val) (hb : (L.val:ℝ)^3 ≤ β) :
    allowance H N L β ≤ constant H * count N / L.val := by
  have hp := width_pos L
  have hx := (pow_pos hp 3).trans_le hb
  rw [as_limit]
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (charge_bound H hn hb) (slope_nn L hx))) (le_of_eq ?_)
  unfold slope coefficient constant
  field_simp

end ChargeLimit.FlatPressure
