import ActualOldNativeActiveGaugeColorSingleRebound432

namespace Step17Source.Occupied.HardTwo
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeAdditiveAxialCurl851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldMatrixAdditiveFace432(Y:Link n→Mat2)(x:Site n)(μ ν:Fin 4):
    actualOldMatrixAdditivePath432 Y x (nativeSelectedFaceRoute μ ν)=
      Y (x,μ)+Y (advance x μ,ν)-Y (advance x ν,μ)-Y (x,ν):=by
  simp only [nativeSelectedFaceRoute,actualOldMatrixAdditivePath432,actualOldMatrixAdditiveRead432,stepEnd]
  rw [advance_comm x μ ν,retreat_advance,retreat_advance]
  abel

theorem actualOldGaugeFaceCurlExpansion432(Y:Link n→Mat2)(a:Fin 3→Cochain n)(x:Site n)(μ ν:Fin 4)
    (ha:∀e,Y e=∑c:Fin 3,(a c e:ℂ) • colorBasis c):
    actualOldMatrixAdditivePath432 Y x (nativeSelectedFaceRoute μ ν)=
      ∑c:Fin 3,(curl (a c) x μ ν:ℂ) • colorBasis c:=by
  rw [actualOldMatrixAdditiveFace432]
  simp only [ha,←Finset.sum_add_distrib,←Finset.sum_sub_distrib,curl,Complex.ofReal_add,Complex.ofReal_sub,
    add_smul,sub_smul]

theorem actualOldGaugeCurlOutputColor432(u:SU2)(a:Fin 3→ℝ)(c:Fin 3):
    colorCoeff (fundamental u⁻¹*(∑d:Fin 3,(a d:ℂ) • colorBasis d)*fundamental u) c=
      ∑d:Fin 3,adjColor u⁻¹ c d*a d:=by
  have hs:∀d:Fin 3,
      fundamental u⁻¹*((a d:ℂ) • colorBasis d)*fundamental u=
      (a d:ℂ) • (fundamental u⁻¹*colorBasis d*fundamental u):=by
    intro d
    simp [Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.mul_sum,Matrix.sum_mul,hs,colorCoeff_sum,colorCoeff_smul]
  apply Finset.sum_congr rfl
  intro d _
  rw [adjColor_eq_colorCoeff,←fund_inv,inv_inv]
  ring

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldGaugeFaceCurlExpansion432
#print axioms Step17Source.Occupied.HardTwo.actualOldGaugeCurlOutputColor432
