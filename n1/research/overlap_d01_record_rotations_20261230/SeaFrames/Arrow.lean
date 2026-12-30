import SeaFrames.NoTies

/-! The tie is assigned zero for pointwise equivariance, including singular configurations. Away from the null tie this is an actual two-valued observable. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords

def arrow (r : ℝ) : ℂ := if r < 0 then -1 else if 0 < r then 1 else 0

theorem arrow_meas : Measurable arrow :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)

theorem arrow_neg (r : ℝ) : arrow (-r) = -arrow r := by
  rcases lt_trichotomy r 0 with h|h|h
  · simp [arrow,h,not_lt.mpr h.le]
  · simp [h,arrow]
  · simp [arrow,h,not_lt.mpr h.le]

theorem arrow_range {r : ℝ} (hr : r ≠ 0) : arrow r = -1 ∨ arrow r = 1 := by
  rcases lt_or_gt_of_ne hr with h|h
  · simp [arrow,h]
  · simp [arrow,h,not_lt.mpr h.le]

theorem arrow_bound (r : ℝ) : ‖arrow r‖ ≤ 1 := by
  by_cases h : r = 0
  · simp [arrow,h]
  · rcases arrow_range h with e|e <;> simp [e]

theorem arrow_covariance {r u : ℝ} {a b : ℂ}
    (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1)
    (h : (u:ℂ) = a * (r:ℂ) * b) : arrow u = a * arrow r * b := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    simp [← Complex.ofReal_neg] at h ⊢ <;> simp [h, arrow_neg]

#print axioms XuGap.SeaFrames.arrow
#print axioms XuGap.SeaFrames.arrow_meas
#print axioms XuGap.SeaFrames.arrow_neg
#print axioms XuGap.SeaFrames.arrow_range
#print axioms XuGap.SeaFrames.arrow_bound
#print axioms XuGap.SeaFrames.arrow_covariance

end XuGap.SeaFrames
