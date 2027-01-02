import TargetBareCloverCanonicalColorUltra432
import TargetBareCloverLiteralRadialCoreUltra432

/-! Literal physical target compact Pauli signal equals native iσ color
read on the identical fundamental. Core canonical T conversion is separate. -/
namespace TargetBareClover
open Matrix Complex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
noncomputable section

theorem actualPaperPauliSignalNativeRead432 (u:Paper.SU2)(a:Fin 3) :
    signal a u = (colorCoeff u.val a:ℂ) := by
  have hReal : ((signal a u).re:ℂ)=signal a u :=
    Complex.conj_eq_iff_re.mp (signal_real a u)
  rw [←hReal]
  congr 1
  rw [signal,colorCoeff,traceReal,actualPaperPauliNativeColor432,Matrix.smul_mul,Matrix.trace_smul]
  norm_num [Complex.div_re,Complex.normSq_apply,Complex.mul_re]
  ring

end
end TargetBareClover
#print axioms TargetBareClover.actualPaperPauliSignalNativeRead432
