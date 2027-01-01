import ActualPortNativeFourierGaugeGeneric432
import ActualPortMarkedAuxCore432
import YM.CF.Fock.Sphere
/-! Explicit anti-linear theta transform of the native Fourier CAR
generators. The intermediate bare operators are the same cut-dependent
puts/takes. The charge inverse is exactly J²=-cut, not an assumed
inverse on the whole space. P reverses the two chiral cut blocks. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1300000
variable {n:Type*}[Fintype n][LinearOrder n]

def actualPortNativeBareOp432(s:Finset n)(i:n):FC n:=if i∈s then takeF i else put i

def actualPortNativeFourierBareCoeff432(s:Finset n)(J:Op n)(i j:n):ℂ:=
  if i∈s then -J i j else if i=j then 1 else 0

def actualPortNativeBareFourierCoeff432(s:Finset n)(J:Op n)(i j:n):ℂ:=
  if i∈s then J i j else if i=j then 1 else 0

def actualPortNativeReflectBareCoeff432(s:Finset n)(P:UNI n)(i j:n):ℂ:=
  if i∈s then Complex.I*P.val j i else -Complex.I*star (P.val j i)

theorem actualPortNativeFourierToBare432(s:Finset n)(J:Op n)
    (hSupport:∀i j,j∉s→J i j=0)(i:n):
    actualPortNativeFourierOp432 s J i=
      ∑j,actualPortNativeFourierBareCoeff432 s J i j • actualPortNativeBareOp432 s j:=by
  unfold actualPortNativeFourierOp432 actualPortNativeFourierBareCoeff432 actualPortNativeBareOp432
  by_cases hi:i∈s
  · rw [if_pos hi,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h:j∈s
    · simp [h,hi]
    · simp [h,hi,hSupport i j h]
  · rw [if_neg hi]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j hj hji; simp [hi,Ne.symm hji]
    · simp

theorem actualPortNativeBareToFourier432(s:Finset n)(J:Op n)
    (hSupport:∀i j,j∉s→J i j=0)(hSq:J*J= -cutM s)(i:n):
    actualPortNativeBareOp432 s i=
      ∑j,actualPortNativeBareFourierCoeff432 s J i j • actualPortNativeFourierOp432 s J j:=by
  unfold actualPortNativeBareOp432 actualPortNativeBareFourierCoeff432
  by_cases hi:i∈s
  · rw [if_pos hi]
    have hsum:(∑j,J i j • actualPortNativeFourierOp432 s J j)=
        -(∑j,∑k,(J i j*J j k) • takeF k):=by
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h:j∈s
      · simp only [actualPortNativeFourierOp432,if_pos h,smul_neg,Finset.smul_sum,smul_smul]
      · simp [hSupport i j h]
    simp only [if_pos hi]
    rw [hsum,Finset.sum_comm]
    simp_rw [←Finset.sum_smul]
    change takeF i= -(∑k,(J*J) i k • takeF k)
    rw [hSq,←Finset.sum_neg_distrib]
    simp only [Matrix.neg_apply,neg_smul,neg_neg]
    rw [Finset.sum_eq_single i]
    · simp [cutM,hi]
    · intro k hk hki; simp [cutM,Matrix.diagonal_apply,Ne.symm hki]
    · simp
  · rw [if_neg hi,Finset.sum_eq_single i]
    · simp [hi,actualPortNativeFourierOp432]
    · intro j hj hji; simp [hi,Ne.symm hji]
    · simp

theorem actualPortNativeThetaBare432(s:Finset n)(P:UNI n)
    (hFlip:∀i j,(i∈s ↔ j∈s)→P.val j i=0)(i:n):
    theta P (actualPortNativeBareOp432 s i)=
      ∑j,actualPortNativeReflectBareCoeff432 s P i j • actualPortNativeBareOp432 s j:=by
  unfold actualPortNativeBareOp432 actualPortNativeReflectBareCoeff432
  by_cases hi:i∈s
  · rw [if_pos hi,theta_down,create_def,Finset.smul_sum]
    simp only [basis_act,smul_smul,hi,if_true]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h:j∈s
    · simp [h,hFlip i j (by simp [hi,h])]
    · simp [h]
  · rw [if_neg hi,theta_up,remove_def,Finset.smul_sum]
    simp only [basis_act,smul_smul,hi,if_false]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h:j∈s
    · simp [h]
    · simp [h,hFlip i j (by simp [hi,h])]

def actualPortNativeReflectFourierCoeff432(s:Finset n)(J:Op n)(P:UNI n)(i k:n):ℂ:=
    ∑j,∑l,star (actualPortNativeFourierBareCoeff432 s J i j) *
      actualPortNativeReflectBareCoeff432 s P j l * actualPortNativeBareFourierCoeff432 s J l k

theorem actualPortNativeThetaFourier432(s:Finset n)(J:Op n)(P:UNI n)
    (hSupport:∀i j,j∉s→J i j=0)(hSq:J*J= -cutM s)
    (hFlip:∀i j,(i∈s ↔ j∈s)→P.val j i=0)(i:n):
    theta P (actualPortNativeFourierOp432 s J i)=
      ∑k,actualPortNativeReflectFourierCoeff432 s J P i k • actualPortNativeFourierOp432 s J k:=by
  rw [actualPortNativeFourierToBare432 s J hSupport i,theta_sum]
  simp_rw [theta_smul,actualPortNativeThetaBare432 s P hFlip,actualPortNativeBareToFourier432 s J hSupport hSq,
    Finset.smul_sum,smul_smul]
  unfold actualPortNativeReflectFourierCoeff432
  simp_rw [Finset.sum_smul,mul_assoc]
  calc
    _=∑j,∑k,∑l,(star (actualPortNativeFourierBareCoeff432 s J i j) *
        (actualPortNativeReflectBareCoeff432 s P j l * actualPortNativeBareFourierCoeff432 s J l k)) •
          actualPortNativeFourierOp432 s J k:=by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_comm]
    _=_:=Finset.sum_comm
end
end Paper
#print axioms Paper.actualPortNativeFourierToBare432
#print axioms Paper.actualPortNativeBareToFourier432
#print axioms Paper.actualPortNativeThetaBare432
#print axioms Paper.actualPortNativeThetaFourier432
