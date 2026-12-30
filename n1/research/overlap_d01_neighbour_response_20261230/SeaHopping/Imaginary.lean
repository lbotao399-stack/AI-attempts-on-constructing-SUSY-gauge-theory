import SeaHopping.Resolvent

/-! The skew part of the centered line has no mass prefactor. The sign is fixed by the original order of the two insertions. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)

theorem skew_mass (U : Config n) (m : ℝ) :
    (1 - overlap U) * star (massive U m) - massive U m * star (1 - overlap U) =
      star (overlap U) - overlap U := by
  rw [mass_star,mass_split,star_sub,star_one,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
  noncomm_ring

include h in
theorem cross_center :
    center U m - star (center U m) =
      raw U m * (star (overlap U) - overlap U) * star (raw U m) := by
  have hs : star (massive U m) * star (raw U m) = 1 := by
    rw [← star_mul,left_inverse h,star_one]
  rw [← skew_mass U m,mul_sub,sub_mul,center,star_mul,
    ← mul_assoc (raw U m) (massive U m),left_inverse h,one_mul,
    ← mul_assoc (raw U m) (1 - overlap U),mul_assoc _ (star (massive U m)),hs,mul_one]

include h in
theorem energy_jump :
    (2:ℂ) • (star (center U m) - center U m) =
      jump U * (raw U m * star (raw U m)) := by
  rw [← neg_sub, cross_center h,← mul_assoc,(jump_commutes h).eq,jump_linear h.1,
    ← neg_sub (star (overlap U)) (overlap U)]
  simp only [smul_neg,mul_neg,neg_mul,mul_smul_comm,smul_mul_assoc]

include h in
theorem jump_expansion :
    (2:ℂ) • (star (center U m) - center U m) =
      jump U + ((1 - m^2:ℝ):ℂ) • (jump U * (center U m * star (center U m))) := by
  rw [energy_jump h,raw_growth h,mul_add,mul_one,mul_smul_comm]

#print axioms XuGap.SeaHopping.skew_mass
#print axioms XuGap.SeaHopping.cross_center
#print axioms XuGap.SeaHopping.energy_jump
#print axioms XuGap.SeaHopping.jump_expansion

end XuGap.SeaHopping
