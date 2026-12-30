import SeaFloor.WeylBasis

/-! The literal unweighted coordinate probes trace the full squared response, including kernel columns. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFloor

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)

include h in
theorem price_column (j : Slot n) :
    power U m (unitRow j) = m * columnMass (star (center U m)) j := by
  rw [power_eq h,unit_dual,column_eq]

include h in
theorem trace_power :
    (∑ j, power U m (unitRow j)) = m * square (center U m) := by
  simp only [price_column h,← Finset.mul_sum]
  rw [← square_star (center U m)]
  rfl

include h in
theorem price_floor (hn : 2 ≤ n) :
    (∑ _ : Slot n, m * gain n) ≤ ∑ j, power U m (unitRow j) := by
  rw [trace_power h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_left_comm _ m]
  exact mul_le_mul_of_nonneg_left (center_floor h hn) h.2.1.le

#print axioms XuGap.SeaFloor.price_column
#print axioms XuGap.SeaFloor.trace_power
#print axioms XuGap.SeaFloor.price_floor

end XuGap.SeaFloor
