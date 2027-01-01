import ActualPortMarkedFinalCore432
/-! A genuine exterior algebra representation of the original native
mixed upper creation and lower Fourier annihilation operators.
The coefficient conjugation is separate, never a hidden phase. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 800000

private theorem antiBNeg (A B:FC n):antiB (-A) B= -(antiB A B):=by simp [antiB,neg_mul,mul_neg,add_comm]
private theorem antiBNegRight (A B:FC n):antiB A (-B)= -(antiB A B):=by simp [antiB,neg_mul,mul_neg,add_comm]

theorem actualPortNativeFourierCAR432(s:Finset n)(J:Op n)
    (hSupport:∀i r,r∉s→J i r=0)(i j:n):
    antiB (actualPortNativeFourierOp432 s J i) (actualPortNativeFourierOp432 s J j)=0:=by
  unfold actualPortNativeFourierOp432
  by_cases hi:i∈s <;> by_cases hj:j∈s
  · rw [if_pos hi,if_pos hj]
    simp_rw [antiBNeg,antiBNegRight,antiB_sum,antiB_sum',antiB_smul,antiB_smul',antiB,take_take,smul_zero,sum_const_zero,neg_zero]
  · rw [if_pos hi,if_neg hj]
    simp_rw [antiBNeg,antiB_sum,antiB_smul,antiB,mixed]
    suffices h:(∑k,J i k • (if k=j then (1:FC n) else 0))=0 by rw [h,neg_zero]
    apply sum_eq_zero
    intro k hk
    by_cases h:k=j
    · rw [if_pos h,h,hSupport i j hj,zero_smul]
    · rw [if_neg h,smul_zero]
  · rw [if_neg hi,if_pos hj,antiB_comm]
    simp_rw [antiBNeg,antiB_sum,antiB_smul,antiB,mixed]
    suffices h:(∑k,J j k • (if k=i then (1:FC n) else 0))=0 by rw [h,neg_zero]
    apply sum_eq_zero
    intro k hk
    by_cases h:k=i
    · rw [if_pos h,h,hSupport j i hi,zero_smul]
    · rw [if_neg h,smul_zero]
  · rw [if_neg hi,if_neg hj,antiB,put_put]

def actualPortNativeReaderLinear432(s:Finset n)(J:Op n):(n→ℂ)→ₗ[ℂ]FC n where
  toFun v:=∑i,v i•actualPortNativeFourierOp432 s J i
  map_add' v w:=by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c v:=by simp [Finset.smul_sum,mul_smul]

theorem actualPortNativeReaderLinearSquare432(s:Finset n)(J:Op n)
    (hSupport:∀i r,r∉s→J i r=0)(v:n→ℂ):
    actualPortNativeReaderLinear432 s J v*actualPortNativeReaderLinear432 s J v=0:=by
  have h:antiB (actualPortNativeReaderLinear432 s J v) (actualPortNativeReaderLinear432 s J v)=0:=by
    unfold actualPortNativeReaderLinear432
    simp only [LinearMap.coe_mk,AddHom.coe_mk]
    rw [antiB_sum]
    simp_rw [antiB_sum',antiB_smul,antiB_smul',actualPortNativeFourierCAR432 s J hSupport,smul_zero,sum_const_zero]
  ext i j; exact add_self_eq_zero.mp (Matrix.ext_iff.mpr h i j)

def actualPortNativeReaderAlg432(s:Finset n)(J:Op n)(hSupport:∀i r,r∉s→J i r=0):
    actualPortGrass432 n→ₐ[ℂ]FC n:=
  ExteriorAlgebra.lift ℂ ⟨actualPortNativeReaderLinear432 s J,actualPortNativeReaderLinearSquare432 s J hSupport⟩

theorem actualPortNativeReaderAlgIota432(s:Finset n)(J:Op n)(hSupport:∀i r,r∉s→J i r=0)(v:n→ℂ):
    actualPortNativeReaderAlg432 s J hSupport (ExteriorAlgebra.ι ℂ v)=
      actualPortNativeReaderLinear432 s J v:=by
  unfold actualPortNativeReaderAlg432
  rw [ExteriorAlgebra.lift_ι_apply]

theorem actualPortNativeReaderAlgAntiIota432(s:Finset n)(J:Op n)(hSupport:∀i r,r∉s→J i r=0)
    (hJ:cc J=J)(v:n→ℂ):
    cc (actualPortNativeReaderAlg432 s J hSupport (ExteriorAlgebra.ι ℂ v))=
      actualPortNativeReaderAnti432 s J v:=by
  rw [actualPortNativeReaderAlgIota432]
  change cc (∑i,v i•actualPortNativeFourierOp432 s J i)=_
  rw [actualPortCCSum432]
  simp only [cc_smul,actualPortCCNativeFourierOp432 s J hJ,actualPortNativeReaderAnti432]
end
end Paper
#print axioms Paper.actualPortNativeFourierCAR432
#print axioms Paper.actualPortNativeReaderLinearSquare432
#print axioms Paper.actualPortNativeReaderAlgIota432
#print axioms Paper.actualPortNativeReaderAlgAntiIota432
