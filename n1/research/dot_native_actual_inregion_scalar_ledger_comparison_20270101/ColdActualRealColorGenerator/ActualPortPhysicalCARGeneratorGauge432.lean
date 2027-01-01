import ActualPortOriginalNativeFourierGauge432
import ActualPortPhysicalPreCARFine432
import ActualPortAdjointColorHom432
import ActualPortPhysicalStrengthGauge432
/-! Literal physical PRE generator covariance in the actual real Pauli
color basis. Native Fourier CAR receives the original tradew action,
then the actual constant symmetric-square/Majorana intertwiner transports
the signed generator to the real adjoint representation. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1400000
variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortNativeFourierGaugeLocal432(X:Sheen m B)(g:Site (More (CSide m B))→E)
    (x:Site (CSide m B))(b:SpinIdx)(a:Fin 3):
    let N:=CSide m B
    let J:=postC X*cutM (Tset N)ᶜ
    let O:=actualPortNativeFourierOp432 (Tset N)ᶜ J
    twist (quantU (tradew N g)) (O ((x,b),(0,a)))=
      ∑c:Fin 3,(each (fund (g (node x)))) c a • O ((x,b),(0,c)):=by
  intro N J O
  rw [actualPortOriginalNativeFourierGauge432 X g]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single b]
    · rw [Fin.sum_univ_one]
      apply Finset.sum_congr rfl
      intro c hc
      congr 1
      have h:=congrArg (fun M:Op (Fin 3)=>M c a) (actualPortActualMatterReindex432 (g (node x)))
      change (matter (g (node x))).val (0,c) (0,a)=each (fund (g (node x))) c a at h
      simpa [tradew,jump_apply] using h
    · intro d hd hdb
      apply Finset.sum_eq_zero
      intro c hc
      have hne:(x,d)≠(x,b):=by simp [hdb]
      simp [tradew,jump_apply,hne]
    · simp
  · intro y hy hyx
    apply Finset.sum_eq_zero
    intro c hc
    apply Finset.sum_eq_zero
    intro d hd
    have hne:(y,c)≠(x,b):=by simp [hyx]
    simp [tradew,jump_apply,hne]
  · simp

theorem actualPortPhysicalCARGenFourierExpansion432(X:Sheen m B)(x:Site (CSide m B))(b:SpinIdx)(a:Fin 3):
    let N:=CSide m B
    let J:=postC X*cutM (Tset N)ᶜ
    actualPortPhysicalCARGen432 X x b a=
      ∑c:Fin 3,star (actualPortAdjointLightMajoranaIntertwiner432 a c) •
        actualPortNativeFourierOp432 (Tset N)ᶜ J ((x,b),(0,c)):=by
  intro N J
  have hJ:cc (postC X*cutM (Tset N)ᶜ)=postC X*cutM (Tset N)ᶜ:=by rw [cc_mul,actualPortPostCReal432 N X,cut_real]
  unfold actualPortPhysicalCARGen432
  dsimp only
  rw [actualPortPhysicalSigmaGenerator432]
  simp only [map_sum,map_smul,actualPortCCSum432,cc_smul]
  apply Finset.sum_congr rfl
  intro c hc
  rw [actualPortNativeReaderAlgAntiGen432 (Tset N)ᶜ (postC X*cutM (Tset N)ᶜ) (actualPortOriginalMarkedRightSupport432 X) hJ]

theorem actualPortMajoranaAdjointStarIntertwine432(g:E):
    each (fund g)*star actualPortAdjointLightMajoranaIntertwiner432=
      star actualPortAdjointLightMajoranaIntertwiner432*actualPortTargetAdjoint432 (actualPortSU2MatrixEquiv432 g):=by
  let T:=actualPortAdjointLightMajoranaIntertwiner432
  let M:=each (fund g)
  let A:=actualPortTargetAdjoint432 (actualPortSU2MatrixEquiv432 g)
  have hL:star T*T=1:=actualPortMajoranaColorUnitary432.1
  have hR:T*star T=1:=actualPortMajoranaColorUnitary432.2
  have hs:A*T=T*M:=actualPortAdjointLightMajoranaIntertwinerSpec432 g
  change M*star T=star T*A
  calc
    _=(star T*T)*(M*star T):=by rw [hL,one_mul]
    _=star T*(T*M)*star T:=by noncomm_ring
    _=star T*(A*T)*star T:=by rw [hs]
    _=star T*A*(T*star T):=by noncomm_ring
    _=_:=by rw [hR,mul_one]

theorem actualPortPhysicalCARGeneratorGauge432(X:Sheen m B)(g:Site (More (CSide m B))→E)
    (x:Site (CSide m B))(b:SpinIdx)(a:Fin 3):
    twist (quantU (tradew (CSide m B) g)) (actualPortPhysicalCARGen432 X x b a)=
      ∑c:Fin 3,actualPortTargetAdjoint432 (actualPortSU2MatrixEquiv432 (g (node x))) c a •
        actualPortPhysicalCARGen432 X x b c:=by
  let N:=CSide m B
  let T:=actualPortAdjointLightMajoranaIntertwiner432
  let A:=actualPortTargetAdjoint432 (actualPortSU2MatrixEquiv432 (g (node x)))
  let M:=each (fund (g (node x)))
  let O:=actualPortNativeFourierOp432 (Tset N)ᶜ (postC X*cutM (Tset N)ᶜ)
  simp only [actualPortPhysicalCARGenFourierExpansion432,map_sum]
  simp_rw [twist_scalar,actualPortNativeFourierGaugeLocal432,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm,show (∑c:Fin 3,∑j:Fin 3,(A c a*star (T c j)) • O ((x,b),(0,j)))=
    ∑j:Fin 3,∑c:Fin 3,(A c a*star (T c j)) • O ((x,b),(0,j)) from Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←Finset.sum_smul,←Finset.sum_smul]
  congr 1
  have h:=congrArg (fun K:Op (Fin 3)=>K j a) (actualPortMajoranaAdjointStarIntertwine432 (g (node x)))
  simp only [Matrix.mul_apply,Matrix.star_apply] at h
  simp only [mul_comm] at h ⊢
  exact h
end
end Paper
#print axioms Paper.actualPortNativeFourierGaugeLocal432
#print axioms Paper.actualPortPhysicalCARGenFourierExpansion432
#print axioms Paper.actualPortMajoranaAdjointStarIntertwine432
#print axioms Paper.actualPortPhysicalCARGeneratorGauge432
