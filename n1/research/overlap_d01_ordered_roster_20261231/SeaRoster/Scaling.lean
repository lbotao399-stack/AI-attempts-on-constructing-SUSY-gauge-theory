import SeaRoster.Multiplicity

/-! A fixed order contributes one explicit binomial multiplier and one high price per extra pair. -/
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
def indexCost (s : ℕ) :=
  matchCount (s+2) * ((s+2).choose s : ℝ)

def markup (s : ℕ) (D H : ℝ) := indexCost s * H^s * (2*D)

theorem indexCost_nn (s : ℕ) : 0 ≤ indexCost s := by
  unfold indexCost
  have h := matchCount_pos (s+2)
  positivity

theorem markup_nn (s : ℕ) {D H : ℝ} (d : 0 ≤ D) (q : 0 ≤ H) :
    0 ≤ markup s D H :=
  mul_nonneg (mul_nonneg (indexCost_nn s) (pow_nonneg q s)) (by positivity)

theorem scale_two (s : ℕ) {p D H T W : ℝ} (q : 0 ≤ H) (w : p*T^2 ≤ 2*D*W) :
    p * allowance T H (s+2) s ≤ markup s D H * W := by
  rw [allowance,Nat.add_sub_cancel_left,markup,indexCost]
  have v := mul_le_mul_of_nonneg_left w
    (mul_nonneg (indexCost_nn s) (pow_nonneg q s))
  unfold indexCost at v
  linarith only [v]

theorem values : indexCost 0 = 3 ∧ indexCost 1 = 45 ∧ indexCost 2 = 630 := by
  norm_num [indexCost,matchCount,Nat.choose]

#print axioms XuGap.SeaRoster.indexCost
#print axioms XuGap.SeaRoster.markup
#print axioms XuGap.SeaRoster.indexCost_nn
#print axioms XuGap.SeaRoster.markup_nn
#print axioms XuGap.SeaRoster.scale_two
#print axioms XuGap.SeaRoster.values

end XuGap.SeaRoster
