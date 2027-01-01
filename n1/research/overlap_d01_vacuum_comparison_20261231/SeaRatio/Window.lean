import SeaRatio.Envelope

/-! Pointwise inequalities for an arbitrary window, with the original Pfaffian retained. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
variable {n : ℕ} [NeZero n] {U : Config n} {β x y : ℝ}
  (ax : Active β U x) (ay : Active β U y) (h : x ≤ y)
  (px : 0 ≤ (vacuum U x).re) (py : 0 ≤ (vacuum U y).re)

include ax in
theorem window_bounds (hn : 2 ≤ n) (W : Set ℝ) :
    0 ≤ inside U x W ∧ inside U x W ≤ 8 * (Fintype.card (Slot n) : ℝ) * ceiling := by
  refine ⟨Finset.sum_nonneg (fun _ hc => response_nonneg ax (mem_window hc).1), ?_⟩
  exact (Finset.sum_le_sum (fun c hc => (response_bounds ax (mem_window hc).1).2)).trans
    (envelope_cap ax.1 hn W)

include ax ay h px py

theorem window_gain (hn : 2 ≤ n) (W : Set ℝ) :
    0 ≤ (vacuum U y).re * inside U y W - (vacuum U x).re * inside U x W ∧
    (vacuum U y).re * inside U y W - (vacuum U x).re * inside U x W ≤
      ((vacuum U y).re - (vacuum U x).re) * (8 * (Fintype.card (Slot n) : ℝ) * ceiling) := by
  simp only [inside,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg (fun _ hc => sub_nonneg.mpr
    (undivided_increasing ax ay h px py (mem_window hc).1)), ?_⟩
  have d := sub_nonneg.mpr (pf_mono U ax.1 ax.2.1.le h px py)
  apply le_trans _ (mul_le_mul_of_nonneg_left (envelope_cap ax.1 hn W) d)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ hc => gain_ceiling ax ay h px py (mem_window hc).1

#print axioms XuGap.SeaRatio.window_bounds
#print axioms XuGap.SeaRatio.window_gain

end XuGap.SeaRatio
