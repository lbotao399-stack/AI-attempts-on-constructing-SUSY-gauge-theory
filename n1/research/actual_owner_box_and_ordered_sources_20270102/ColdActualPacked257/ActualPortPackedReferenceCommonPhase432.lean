import ActualPortMarkedFinalCore432
import ActualPortCenteredAdditiveScale432
/-! Empty PRE reference scalar is unchanged by the same common i
phase on the doubled exterior source when the physical slot number
is even. This is determinant one for two copies, not a guessed
reference phase or field-dependent normalization. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 700000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
theorem actualPortPackedReferenceCommonPhase432(s:Finset n)(J P:Op n)
    (he:Even (Fintype.card n)):
    actualPortMarkedNativeFiber432 s (-J) P []=actualPortMarkedNativeFiber432 s J P []:=by
  unfold actualPortMarkedNativeFiber432
  simp only [List.map_nil,actualPortGrassWord432,List.map_nil,List.prod_nil,mul_one]
  let B:=cutM sᶜ
  let G:=B-(1-B)
  let D:=B*P+(1-B)*(1-P)
  let K:=actualPortMarkedNativeKernel432 J G D
  have hneg:actualPortMarkedNativeKernel432 (-J) G D=(-1:ℂ) • K:=by
    unfold K actualPortMarkedNativeKernel432
    ext i j
    cases i <;> cases j <;> simp [neg_mul,Matrix.neg_apply]
  change actualPortBerezinLight432 (actualPortGrassGaussian432
    (actualPortMarkedNativeKernel432 (-J) G D))=actualPortBerezinLight432 (actualPortGrassGaussian432 K)
  rw [hneg]
  have hi:Complex.I*Complex.I*(-1)=1:=by rw [Complex.I_mul_I];norm_num
  have h:=actualPortCenteredAdditiveScale432 K (-1) Complex.I Complex.I_ne_zero hi 1
  simp only [mul_one,map_one] at h
  obtain ⟨k,hk⟩:=he
  have hd:Complex.I^Fintype.card (n⊕n)=1:=by
    rw [Fintype.card_sum,←two_mul,hk,←two_mul,←mul_assoc,pow_mul]
    have h4:Complex.I^(2*2)=1:=by norm_num [show (2*2:ℕ)=4 by decide, pow_succ,Complex.I_mul_I]
    rw [h4,one_pow]
  rw [hd,inv_one,one_mul] at h
  exact h
end
end Paper
#print axioms Paper.actualPortPackedReferenceCommonPhase432
