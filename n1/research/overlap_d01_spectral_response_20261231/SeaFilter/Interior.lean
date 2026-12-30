import SeaFilter.Fraction

/-! A fixed open band for all finite tori of side at least two. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)

def middle : Set ℝ := {c | 1/400 < c^2 ∧ c^2 < 399/400}

def proportion (l : ℕ) : ℝ := if 3 ≤ l then 1/40 else 1/80

def retained (l : ℕ) : ℝ := if 3 ≤ l then 143/800 else 71/800

theorem middle_meas : MeasurableSet middle :=
  (isOpen_lt continuous_const (continuous_id.pow 2) |>.inter
    (isOpen_lt (continuous_id.pow 2) continuous_const)).measurableSet

theorem middle_level : tailLevel middle (1/100) := by
  intro c hc hu hw
  change ¬ (1/400 < c^2 ∧ c^2 < 399/400) at hw
  have le : c^2 ≤ 1 := by nlinarith
  unfold bell
  by_cases h : 1/400 < c^2
  · have x : 399/400 ≤ c^2 := le_of_not_gt (fun he => hw ⟨h,he⟩)
    nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr le)]
  · nlinarith [sq_nonneg (c^2)]

theorem enough (adm : gaugeDensity β U ≠ 0) (hn : 2 ≤ n) :
    (Fintype.card (Slot n) : ℝ) * proportion n ≤ occupancy U middle := by
  refine le_trans ?_ (occupancy_min adm hn middle_level (by norm_num) (by norm_num))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold proportion rate
  split <;> norm_num

theorem retained_eq (l : ℕ) : retained l = rate l - 57/8 * (1/100) := by
  unfold retained rate
  split <;> norm_num

theorem retained_pos (l : ℕ) : 0 < retained l := by
  unfold retained
  split <;> norm_num

include h in
theorem enough_signal (hn : 2 ≤ n) :
    (Fintype.card (Slot n) : ℝ) * retained n ≤ inside U m middle := by
  rw [retained_eq]
  exact inside_min h hn middle_level (by norm_num)

#print axioms XuGap.SeaFilter.middle
#print axioms XuGap.SeaFilter.proportion
#print axioms XuGap.SeaFilter.retained
#print axioms XuGap.SeaFilter.middle_meas
#print axioms XuGap.SeaFilter.middle_level
#print axioms XuGap.SeaFilter.enough
#print axioms XuGap.SeaFilter.retained_eq
#print axioms XuGap.SeaFilter.retained_pos
#print axioms XuGap.SeaFilter.enough_signal

end XuGap.SeaFilter
