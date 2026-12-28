import D4Bridge.GraphContinuity

/-! Interpolate every smooth graph seminorm between the Hilbert norm and a higher seminorm. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : UnitResolution H)

theorem graph_interpolation (x : R.smooth) (m : ℕ) :
    R.pieces.p m x ≤ Real.sqrt (‖(x:H)‖ * R.pieces.p (m+m) x) := by
  apply R.pieces.least
  intro j
  have a : ‖R.band j x‖ ≤ ‖(x:H)‖ := by
    simpa only [one_mul] using (R.band j).le_of_opNorm_le (R.contract j) x
  have h := R.pieces.dom (m+m) j x
  have k := mul_le_mul a h (by positivity) (norm_nonneg _)
  apply Real.le_sqrt_of_sq_le
  rw [pow_add] at k
  change ((1+(j:ℝ))^m * ‖R.band j x‖)^2 ≤ _
  change ‖R.band j x‖ * ((1+(j:ℝ))^m * (1+(j:ℝ))^m * ‖R.band j x‖) ≤ _ at k
  exact (by ring : ((1+(j:ℝ))^m * ‖R.band j x‖)^2 =
    ‖R.band j x‖ * ((1+(j:ℝ))^m * (1+(j:ℝ))^m * ‖R.band j x‖)).trans_le k

theorem bounded_graph_limit {y : ℕ → R.smooth} {x : R.smooth} {C : ℝ} {m : ℕ}
    (h : Tendsto (fun n => (y n : H)) atTop (𝓝 (x:H)))
    (b : ∀ n, R.pieces.p (m+m) (y n) ≤ C) :
    Tendsto (fun n => R.pieces.p m (y n-x)) atTop (𝓝 0) := by
  have g := (tendsto_iff_norm_sub_tendsto_zero.mp h).mul_const (C + R.pieces.p (m+m) x)
  refine squeeze_zero (fun n => apply_nonneg _ _) (fun n => ?_)
    (by simpa only [zero_mul,Real.sqrt_zero] using g.sqrt)
  apply (graph_interpolation R (y n-x) m).trans
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [sub_eq_add_neg]
  apply (map_add_le_add _ _ _).trans
  rw [map_neg_eq_map]
  exact add_le_add (b n) le_rfl

#print axioms XuGap.NativeSchwartz.graph_interpolation
#print axioms XuGap.NativeSchwartz.bounded_graph_limit
end XuGap.NativeSchwartz
