import SeaTrim.Pointwise

/-! Explicit uniform constants for a fixed order, independent of the number of heights and rows. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTrim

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
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
open SeaSquare

def balance (s : ℕ) := 2 / (s : ℝ)

theorem balance_pos (s : ℕ) (h : 0 < s) : 0 < balance s := by
  unfold balance
  positivity

theorem fee_six : fee 1 (balance 1) = 27/4 := by norm_num [fee,balance]

theorem fee_eight : fee 2 (balance 2) = 16 := by norm_num [fee,balance]

theorem fee_identity (s : ℕ) (h : 0 < s) :
    fee s (balance s) = (1+balance s)^s * (((s:ℝ)+2)/2)^2 := by
  have q := balance_pos s h
  rw [fee,pow_add,mul_div_assoc,← div_pow]
  have e : (1+balance s)/balance s = ((s:ℝ)+2)/2 := by
    rw [div_eq_iff q.ne',balance]
    field_simp
  rw [e]

theorem fee_growth (s : ℕ) (h : 0 < s) :
    fee s (balance s) ≤ Real.exp 2 * (((s:ℝ)+2)/2)^2 := by
  rw [fee_identity s h]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have e : 1 + balance s ≤ Real.exp (balance s) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have v := balance_pos s h
  apply (pow_le_pow_left₀ (by positivity) e s).trans
  rw [← Real.exp_nat_mul, balance,mul_div_cancel₀ _ (show (s:ℝ) ≠ 0 by positivity)]

theorem six_amount (D : ℝ) : price 1 (balance 1) D = 405/4 * D := by
  rw [price,fee_six]
  norm_num [matchCount]

theorem six_turns : turns (1+2) = 7 := by norm_num [turns]

#print axioms XuGap.SeaTrim.balance
#print axioms XuGap.SeaTrim.balance_pos
#print axioms XuGap.SeaTrim.fee_six
#print axioms XuGap.SeaTrim.fee_eight
#print axioms XuGap.SeaTrim.fee_identity
#print axioms XuGap.SeaTrim.fee_growth
#print axioms XuGap.SeaTrim.six_amount
#print axioms XuGap.SeaTrim.six_turns

end XuGap.SeaTrim
