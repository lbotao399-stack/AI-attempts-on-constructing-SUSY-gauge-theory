import SeaTranslations.Clifford

/-! The normalized difference of two distinct Clifford generators is again an odd Hermitian unit with the same bilinear transpose identity. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping

def scaleTwo : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)

theorem scaleTwo_real : star scaleTwo = scaleTwo := by simp [scaleTwo]

theorem scaleTwo_square : (scaleTwo * scaleTwo) + (scaleTwo * scaleTwo) = 1 := by
  unfold scaleTwo
  norm_cast
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

variable {i j : Fin 4} (h : i ≠ j)

include h in
theorem bisector_square :
    (gammaSpin i - gammaSpin j) * (gammaSpin i - gammaSpin j) = 1 + 1 := by
  rw [mul_sub,sub_mul,sub_mul,gamma_sq,gamma_sq,gamma_cliff i j h]
  abel

def bisector (h : i ≠ j) : Normal where
  A := scaleTwo • (gammaSpin i - gammaSpin j)
  hermitian := by rw [star_smul,scaleTwo_real,star_sub,gamma_star,gamma_star]
  unit := by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,bisector_square h,smul_add,
      ← add_smul,scaleTwo_square,one_smul]
  odd := by
    rw [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,grading_gamma,grading_gamma]
    simp only [smul_sub,smul_neg]
    abel
  skew := by
    rw [Matrix.transpose_smul,Matrix.transpose_sub,smul_mul_assoc,mul_smul_comm,
      sub_mul,mul_sub,gamma_transpose_spinJ,gamma_transpose_spinJ]

#print axioms XuGap.SeaTranslations.scaleTwo
#print axioms XuGap.SeaTranslations.scaleTwo_real
#print axioms XuGap.SeaTranslations.scaleTwo_square
#print axioms XuGap.SeaTranslations.bisector_square
#print axioms XuGap.SeaTranslations.bisector

end XuGap.SeaTranslations
