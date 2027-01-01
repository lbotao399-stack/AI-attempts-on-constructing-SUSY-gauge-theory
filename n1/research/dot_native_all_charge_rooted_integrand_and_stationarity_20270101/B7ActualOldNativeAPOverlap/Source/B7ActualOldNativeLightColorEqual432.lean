import B7ActualOldAuthorActualColorIntertwiner432
import ActualPortAdjointColorHom432

/-! Exact original real i-Pauli color coefficients equal the literal
native target real-Pauli color coefficients. Their two previously
verified symmetric-square intertwiners differ by the scalar −i. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open Matrix Complex
open scoped Matrix
open B7ActualOldAuthorPhysicalGroup B7ActualOldAuthorColor

theorem oldAuthorColorPhase432:C=(-I:ℂ) • Paper.actualPortAdjointLightIntertwiner432:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [C,h,rt,Paper.actualPortAdjointLightIntertwiner432,YM.CF.SU.rt,Matrix.smul_apply,smul_eq_mul] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem oldNativeLightColorEqual432(u:XuGap.ActualSU2HaarU01.SU2):
    oldAdj u=(Paper.actualPortRealColorHom432 (groupEquiv u)).val:=by
  have ho:=actual_color_intertwiner u
  rw [oldAuthorColorPhase432,mul_smul_comm,smul_mul_assoc] at ho
  have ho':oldAdj u*Paper.actualPortAdjointLightIntertwiner432=
      Paper.actualPortAdjointLightIntertwiner432*YM.CF.SU.each (YM.CF.SU.fund (groupEquiv u)):=by
    apply smul_right_injective (Matrix (Fin 3) (Fin 3) ℂ) (neg_ne_zero.mpr Complex.I_ne_zero)
    exact ho
  have ht:=Paper.actualPortAdjointLightIntertwiner432_spec (groupEquiv u)
  have he:=ho'.trans ht.symm
  rw [Paper.actualPortRealColorHomLiteral432]
  calc
    _=oldAdj u*Paper.actualPortAdjointLightIntertwiner432*star Paper.actualPortAdjointLightIntertwiner432:=by rw [mul_assoc,Paper.actualPortAdjointLightIntertwinerUnitary432.2,mul_one]
    _=_:=by rw [he,mul_assoc,Paper.actualPortAdjointLightIntertwinerUnitary432.2,mul_one]
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldNativeLightColorEqual432
