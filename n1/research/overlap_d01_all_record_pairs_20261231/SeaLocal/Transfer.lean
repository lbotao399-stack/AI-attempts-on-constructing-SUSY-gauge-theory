import SeaLocal.Speed
import SeaLocal.Removal

/-! The whole Pfaffian pays for one adjoint resolvent, even on the kernel. -/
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
variable (px : 0 ≤ (vacuum U x).re) (py : 0 ≤ (vacuum U y).re)

include ax

theorem component_control (v : Vec n) {b L : ℝ} (bp : b < 1) (lp : 0 ≤ L)
    (hL : x^2*(1-b)+b ≤ L^2*(1-b)) (hb : c^2 ≤ b) :
    component U v c ≤ L * speed U x v c := by
  have e : x^2 ≤ L^2 := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr bp)
    linarith only [hL,hb,sq_nonneg c]
  have a : cost x c ≤ (1-c^2)*L^2 := by
    unfold cost
    linarith only [hL,hb,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr hb)]
  apply le_of_sq_le_sq _ (mul_nonneg lp (speed_nonneg _ _ _ _))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hb.trans_lt bp))
  rw [← speed_square ax, mul_pow L,← mul_assoc]
  exact mul_le_mul_of_nonneg_right a (sq_nonneg _)

include h px py

theorem speed_transfer (hy : y ≤ 1) (v : Vec n) (hc : c ∈ spectrumRows U) :
    (vacuum U x).re * speed U x v c ≤ (vacuum U y).re * speed U y v c := by
  have ay : Active β U y := ⟨ax.1,ax.2.1.trans_le h,hy⟩
  apply le_of_sq_le_sq _ (mul_nonneg py (speed_nonneg _ _ _ _))
  rw [mul_pow,mul_pow,speed_eq ax,speed_eq ay,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [intensity,intensity,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (cost_pos ax c) (cost_pos ay c)]
  linarith only [mul_le_mul_of_nonneg_right (mass_removal ax h px py hy hc)
    (sub_nonneg.mpr (gap_to_one ax.1 hc))]

#print axioms XuGap.SeaLocal.component_control
#print axioms XuGap.SeaLocal.speed_transfer

end XuGap.SeaLocal
