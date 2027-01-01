import SeaRoster.Slots

/-! Count the possible positions of the required high contractions. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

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
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
variable {α γ : Type*} {k d : ℕ}
def matchCount : ℕ → ℝ
  | 0 => 1
  | j+1 => (1+2*(j:ℝ)) * matchCount j

def allowance (T H : ℝ) (j k : ℕ) : ℝ :=
  matchCount j * (j.choose k : ℝ) * H^k * T^(j-k)

theorem matchCount_pos (j : ℕ) : 0 < matchCount j := by
  induction j with
  | zero => exact zero_lt_one
  | succ j ih => rw [matchCount]; positivity

variable {T H : ℝ}

theorem allowance_nn (a : 0 ≤ T) (b : 0 ≤ H) (j k : ℕ) :
    0 ≤ allowance T H j k := by
  have := matchCount_pos j
  unfold allowance
  positivity

theorem base_bound (T H : ℝ) (j : ℕ) :
    allowance T H (j+1) 0 = (1+2*(j:ℝ)) * (T * allowance T H j 0) := by
  simp only [allowance,Nat.choose_zero_right,Nat.cast_one,pow_zero,Nat.sub_zero,matchCount,
    pow_succ]
  ring

theorem two_options (T H : ℝ) (j k : ℕ) :
    allowance T H (j+1) (k+1) =
      (1+2*(j:ℝ)) * (T * allowance T H j (k+1) + H * allowance T H j k) := by
  simp only [allowance,matchCount,Nat.choose_succ_succ,Nat.cast_add,Nat.add_sub_add_right]
  by_cases h : k < j
  · rw [show j-k = j-(k+1)+1 by omega,pow_succ T,pow_succ H]
    ring
  rw [Nat.choose_eq_zero_of_lt (show j < k+1 by omega),Nat.cast_zero,pow_succ H]
  ring

#print axioms XuGap.SeaRoster.matchCount
#print axioms XuGap.SeaRoster.allowance
#print axioms XuGap.SeaRoster.matchCount_pos
#print axioms XuGap.SeaRoster.allowance_nn
#print axioms XuGap.SeaRoster.base_bound
#print axioms XuGap.SeaRoster.two_options

end XuGap.SeaRoster
