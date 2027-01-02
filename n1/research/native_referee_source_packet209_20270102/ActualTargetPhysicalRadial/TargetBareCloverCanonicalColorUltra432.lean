import TargetBareCloverLiteralRadialCoreUltra432
import XuGap.ActualU1AdjointAlgebraU01

/-! Exact literal target Pauli matrices and original native color basis.
The original native basis is iσ, so the canonical generator T=-iσ/2
requires one and only one factor -1/2. The target signal itself equals
native colorCoeff on the identical compact fundamental matrix. -/
namespace TargetBareClover
open Matrix Complex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
noncomputable section

theorem actualPaperPauliNativeColor432 (a:Fin 3) :
    colorBasis a = Complex.I • Paper.pauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [colorBasis,Paper.pauli,Complex.I_sq]

def actualPaperCanonicalGenerator432 (a:Fin 3) : Mat2 :=
  ((-(1/2:ℝ):ℝ):ℂ) • colorBasis a

theorem actualPaperCanonicalGeneratorPauli432(a:Fin 3):
    actualPaperCanonicalGenerator432 a = (-(Complex.I/2)) • Paper.pauli a := by
  rw [actualPaperCanonicalGenerator432,actualPaperPauliNativeColor432,smul_smul]
  congr 1
  push_cast
  ring

theorem actualPaperCanonicalGeneratorNativeRead432 (a b:Fin 3) :
    colorCoeff (actualPaperCanonicalGenerator432 a) b =
      if a=b then -(1/2:ℝ) else 0 := by
  rw [actualPaperCanonicalGenerator432,colorCoeff_smul,colorCoeff_basis]
  by_cases h:a=b <;> simp [h,eq_comm]

end
end TargetBareClover
#print axioms TargetBareClover.actualPaperPauliNativeColor432
#print axioms TargetBareClover.actualPaperCanonicalGeneratorNativeRead432
