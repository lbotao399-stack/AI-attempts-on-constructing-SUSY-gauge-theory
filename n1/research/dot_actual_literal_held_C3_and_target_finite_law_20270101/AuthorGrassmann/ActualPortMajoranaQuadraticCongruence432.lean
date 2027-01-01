import ActualPortAdjointLightPairing432
import ActualPortColorBasisOverlap432

/-! The phase-corrected real color transformation takes the target
spin/color charge pairing to the original native Majorana form,
and transports the quadratic matrix with its exact sign. -/
namespace Paper
open YM YM.CF YM.CF.Lat Matrix
open scoped Matrix.Norms.L2Operator Matrix Kronecker
noncomputable section
set_option maxHeartbeats 800000

theorem actualPortMajoranaColorUnitary432 :
    star actualPortAdjointLightMajoranaIntertwiner432*actualPortAdjointLightMajoranaIntertwiner432=1∧
      actualPortAdjointLightMajoranaIntertwiner432*star actualPortAdjointLightMajoranaIntertwiner432=1 := by
  unfold actualPortAdjointLightMajoranaIntertwiner432
  have hi : Complex.I * star Complex.I=1 := by
    change Complex.I * (starRingEnd ℂ) Complex.I=1
    rw [show (starRingEnd ℂ) Complex.I = -Complex.I from Complex.conj_I,mul_neg,Complex.I_mul_I,neg_neg]
  have hi' : star Complex.I * Complex.I=1 := by rw [mul_comm,hi]
  simp only [star_smul,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,smul_smul,hi,hi',one_smul]
  exact actualPortAdjointLightIntertwinerUnitary432

theorem actualPortMajoranaSpinColorCongruence432 {s:Type*}[Fintype s][DecidableEq s](C:Op s):
    ((1:Op s) ⊗ₖ actualPortAdjointLightMajoranaIntertwiner432)ᵀ *
      (C ⊗ₖ (1:Op (Fin 3))) *
      ((1:Op s) ⊗ₖ actualPortAdjointLightMajoranaIntertwiner432)=
        C ⊗ₖ YM.CF.SU.Pair.pairing := by
  rw [←Matrix.kroneckerMap_transpose,Matrix.transpose_one,op_kron_mul,op_kron_mul,
    one_mul,mul_one,mul_one,actualPortAdjointLightMajoranaIntertwinerPair432]

theorem actualPortMajoranaQuadraticTransport432 {n:Type*}[Fintype n][DecidableEq n]
    (U : UNI n)(C D : Op n):
    U.valᵀ*(C*(twist U D))*U.val = (U.valᵀ*C*U.val)*D := by
  rw [twist_formula]
  calc
    _ = ((U.valᵀ*C*U.val)*D)*(star U.val*U.val) := by noncomm_ring
    _ = _ := by rw [U.property.1,mul_one]

end
end Paper
#print axioms Paper.actualPortMajoranaColorUnitary432
#print axioms Paper.actualPortMajoranaSpinColorCongruence432
#print axioms Paper.actualPortMajoranaQuadraticTransport432
