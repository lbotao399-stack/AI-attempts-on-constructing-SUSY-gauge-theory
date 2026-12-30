import SeaTranslations.Basis

/-! A Clifford normal implements a reflection. The factor i makes the unitary preserve the ordered charge form. -/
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

structure Normal where
  A : SpinM
  hermitian : star A = A
  unit : A * A = 1
  odd : gradingSpin * A = -(A * gradingSpin)
  skew : Aᵀ * spinJ = spinJ * A

def clifford (i : Fin 4) : Normal :=
  ⟨gammaSpin i,gamma_star i,gamma_sq i,grading_gamma i,gamma_transpose_spinJ i⟩

def reflectSpin (v : Normal) : SpinM := Complex.I • (gradingSpin * v.A)

variable (v : Normal)

theorem reflect_star : star (reflectSpin v) = reflectSpin v := by
  rw [reflectSpin,star_smul,star_mul,grading_star,v.hermitian,v.odd,
    Complex.star_def,Complex.conj_I,neg_smul,smul_neg]

theorem reflect_square : reflectSpin v * reflectSpin v = 1 := by
  rw [reflectSpin,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul]
  rw [mul_assoc,← mul_assoc v.A,← neg_eq_iff_eq_neg.mpr v.odd,neg_mul,mul_assoc gradingSpin v.A,
    v.unit,mul_one,mul_neg,grading_sq,neg_neg]

theorem reflect_charge :
    (star (reflectSpin v))ᵀ * chargeSpin = chargeSpin * reflectSpin v := by
  rw [reflect_star,reflectSpin,Matrix.transpose_smul,Matrix.transpose_mul,
    grading_transpose,chargeSpin,smul_mul_assoc,mul_smul_comm]
  congr 1
  rw [neg_mul,mul_neg,neg_mul,mul_assoc,← mul_assoc gradingSpin,grading_spinJ_commute,
    mul_assoc,grading_sq,mul_one,v.skew,mul_assoc,← mul_assoc gradingSpin,grading_sq,one_mul]

#print axioms XuGap.SeaTranslations.Normal
#print axioms XuGap.SeaTranslations.clifford
#print axioms XuGap.SeaTranslations.reflectSpin
#print axioms XuGap.SeaTranslations.reflect_star
#print axioms XuGap.SeaTranslations.reflect_square
#print axioms XuGap.SeaTranslations.reflect_charge

end XuGap.SeaTranslations
