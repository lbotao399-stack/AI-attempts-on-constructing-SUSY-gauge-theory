import Step05ActualNativeQuaternionDerivative432

/-! Literal native color read and quaternion imaginary coordinate
are the same for an actual SU2 element. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualRepairCompactAngle851
open scoped Matrix BigOperators
noncomputable section

theorem rawTopNativeColorQuaternionRead432(u:SU2)(c:Fin 3):
    colorCoeff (fundamental u) c=actualOldQuaternionRead432 u c:=by
  conv_lhs=>rw [actualOldCompactQuaternionForm432 u]
  fin_cases c <;> simp [colorCoeff,traceReal,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,
    quat,actualOldQuaternionRead432,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im] <;> ring

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.rawTopNativeColorQuaternionRead432
