import SeaFloor.Difference

/-! From the circle identity to the unscaled positive-mass contraction. The complement is not divided by the sea mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFloor

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)

include h in
theorem dirac_norm : ‖overlap U‖ ≤ 1 := by
  have t := norm_add_le (overlap U) (star (overlap U))
  rw [circle h,← two_smul ℂ, norm_smul, Complex.norm_two,norm_star] at t
  have q : ‖inverseEnergy U‖ = ‖overlap U‖ * ‖overlap U‖ :=
    Matrix.l2_opNorm_conjTranspose_mul_self _
  rw [q] at t
  nlinarith

include h in
theorem sea_norm : ‖massive U m‖ ≤ 1 := by
  unfold massive
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,norm_one,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg h.2.1.le,Real.norm_of_nonneg (sub_nonneg.mpr h.2.2)]
  nlinarith [dirac_norm h,h.2.2]

include h in
theorem complement_le : square (1 - overlap U) ≤ square (center U m) := by
  have e : massive U m * center U m = 1 - overlap U := by
    rw [center,← mul_assoc,right_inverse h,one_mul]
  rw [← e]
  apply (left_square _ _).trans
  apply mul_le_of_le_one_left (square_nonneg _)
  exact pow_le_one₀ (norm_nonneg _) (sea_norm h)

#print axioms XuGap.SeaFloor.dirac_norm
#print axioms XuGap.SeaFloor.sea_norm
#print axioms XuGap.SeaFloor.complement_le

end XuGap.SeaFloor
