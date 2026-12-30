import SeaTranslations.Result

/-! Exact jump polynomial in the original inverse energy. No division by the height is used. -/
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

def bell (c : ℝ) : ℝ := 4 * c^2 * (1-c^2)

include h

theorem circle_square :
    (overlap U - star (overlap U)) * (overlap U - star (overlap U)) =
      (4:ℂ) • (inverseEnergy U * inverseEnergy U - inverseEnergy U) := by
  have e (A B : Op n) :
      (A-B)*(A-B) = (A+B)*(A+B) - (A*B+A*B) - (B*A+B*A) := by noncomm_ring
  rw [e,circle h,← (overlap_normal h.1).eq]
  change (inverseEnergy U + inverseEnergy U) * (inverseEnergy U + inverseEnergy U) -
      (inverseEnergy U + inverseEnergy U) - (inverseEnergy U + inverseEnergy U) = _
  simp only [mul_add,add_mul]
  module

theorem jump_height (c : ℝ) :
    -(jump U * (jump U * heightProjection U c)) =
      (((4 * bell c:ℝ):ℂ)) • heightProjection U c := by
  rw [← mul_assoc,jump_linear h.1,smul_mul_assoc,mul_smul_comm,circle_square h,
    smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,sub_mul,mul_assoc,height_energy,
    mul_smul_comm,height_energy]
  simp only [smul_smul,bell,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  module

theorem rotor_projection (c : ℝ) : Commute (rotorH U) (heightProjection U c) := by
  rw [rotor_linear]
  exact ((height_commutes (energy_overlap h) c).symm.smul_left _).sub_left (Commute.one_left _)

#print axioms XuGap.SeaFilter.bell
#print axioms XuGap.SeaFilter.circle_square
#print axioms XuGap.SeaFilter.jump_height
#print axioms XuGap.SeaFilter.rotor_projection

end XuGap.SeaFilter
