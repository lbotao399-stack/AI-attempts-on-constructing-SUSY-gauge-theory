import ActualOldNativeBroadChartScaleChoice432

/-! The fixed original broad chart constants leave a positive
small-threshold band. At fixed geometry, actual schedule data with
t→0, r→∞, N→∞ eventually satisfy all numerical threshold/radius
requirements of the physical broad-stage receiver. -/
namespace Step17Source.Occupied.Marked
open Filter
open scoped Topology
noncomputable section

theorem actualBroadChartT_positive432(L K:ℕ)(d w δF:ℝ)
    (hd:0<d)(hw:0<w)(hδF:0<δF):
    0<actualBroadChartT432 L K d w δF:=by
  have hmax:0<max d w:=hd.trans_le (le_max_left _ _)
  have hF:0≤actualBroadChartF432 L K d w:=by
    unfold actualBroadChartF432
    positivity
  have hC:0<actualBroadChartC432 L K d w:=by
    unfold actualBroadChartC432
    positivity
  unfold actualBroadChartT432
  apply lt_min
  · apply div_pos
    · exact lt_min zero_lt_one hδF
    · positivity
  · positivity

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBroadChartT_positive432
