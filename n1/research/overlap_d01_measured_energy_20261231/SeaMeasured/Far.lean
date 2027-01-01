import SeaMeasured.Capacity

/-! Pay the whole far row after dividing by the microscopic positive mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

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
variable (r : FixedRegulator) {τ K w : ℝ}
variable (hu : probeMass r τ ≤ 1) (hb : Budget r (probeMass r τ) (costAt K w τ))
theorem far_bill {C N V : ℝ} (hc : 0 ≤ C) (hv : 0 ≤ V) (hn : 0 ≤ N)
    {P : ℝ} (hs : N * r.spacing ^ 4 ≤ P) (h : r.spacing ^ 2 * Real.exp τ ≤ 1) :
    N * ((C * r.spacing ^ 8 * V) / probe r τ) ≤ (2 * P * C) * V := by
  have ha := r.spacing_pos
  calc
    _ = 2 * (N * r.spacing ^ 4) * (r.spacing ^ 2 * Real.exp τ) * C * V := by
      rw [probe,probeMass,Real.exp_neg]
      field_simp
      ring
    _ ≤ 2 * (N * r.spacing ^ 4) * 1 * C * V :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (by positivity)) hc) hv
    _ ≤ _ := by
      rw [mul_one]
      gcongr

#print axioms XuGap.SeaMeasured.far_bill

end XuGap.SeaMeasured
