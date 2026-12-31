import SeaLocal.Speed

/-! Native centered inverse, its normality and the exact signed difference at two sea masses. -/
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
variable (ax : Active β U x) (ay : Active β U y)

include ax

theorem center_normal : Commute (star (center U x)) (center U x) := by
  have e := (central ax _ (overlap_normal ax.1)).star_star
  rw [star_star] at e
  exact central ax _ e.symm

theorem center_length (v : Vec n) :
    ‖act (center U x) v‖ = ‖act (star (center U x)) v‖ := by
  have e := adj_square (star (center U x)) v
  rw [star_star,(center_normal ax).eq,adj_square] at e
  have h : ‖act (star (center U x)) v‖^2 = ‖act (center U x) v‖^2 :=
    Complex.ofReal_injective e
  nlinarith [norm_nonneg (act (center U x) v),norm_nonneg (act (star (center U x)) v)]

include ay

theorem center_change :
    center U x - center U y = ((y-x:ℝ):ℂ) • (center U x * center U y) := by
  have e : massive U y - massive U x = ((y-x:ℝ):ℂ) • (1-overlap U) := by
    rw [mass_split,mass_split,Complex.ofReal_sub]; module
  have d : raw U x - raw U y =
      raw U x * (massive U y - massive U x) * raw U y := by
    rw [mul_sub,sub_mul,left_inverse ax,mul_assoc,right_inverse ay,mul_one,one_mul]
  rw [center,center,← sub_mul,d,e,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_assoc]

theorem product_commutes :
    Commute (inverseEnergy U) (center U x * center U y) :=
  (energy_center ax).mul_right (energy_center ay)

#print axioms XuGap.SeaLocal.center_normal
#print axioms XuGap.SeaLocal.center_length
#print axioms XuGap.SeaLocal.center_change
#print axioms XuGap.SeaLocal.product_commutes

end XuGap.SeaLocal
