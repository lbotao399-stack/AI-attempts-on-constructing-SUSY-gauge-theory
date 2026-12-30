import SeaLocal.Price
import SeaLocal.Speed

/-! The coordinate trace of the full centered energy is twice the Pfaffian slope divided by the mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaLocal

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
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}
variable (ax : Active β U x) (h : x ≤ y)

theorem component_sum (U : Config n) (c : ℝ) :
    ∑ j : Slot n, component U (dual (unitRow j)) c ^ 2 = count U c := by
  simp only [component,unit_dual,← column_eq,← projected_size]
  rfl

include ax

theorem work_sum :
    x/2 * ∑ j : Slot n, work U x (dual (unitRow j)) = totalSlope U x := by
  simp only [← work_total ax,speed_eq ax]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.mul_sum,component_sum,slope]
  ring

theorem trace_charge (hy : x ≤ y)
    (px : 0 ≤ (vacuum U x).re) (py : 0 ≤ (vacuum U y).re) :
    (y-x)*x*(∑ j : Slot n, (vacuum U x).re * work U x (dual (unitRow j))) ≤
    2*((vacuum U y).re - (vacuum U x).re) := by
  have e := slope_charge ax hy px py
  rw [← work_sum ax] at e
  rw [← Finset.mul_sum]
  linarith only [e]

#print axioms XuGap.SeaLocal.component_sum
#print axioms XuGap.SeaLocal.work_sum
#print axioms XuGap.SeaLocal.trace_charge

end XuGap.SeaLocal
