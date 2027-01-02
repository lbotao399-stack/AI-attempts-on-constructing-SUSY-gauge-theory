import ActualPortOriginalReflectLocal432
import ActualPortPhysicalReflectedSigmaCoefficients432

/-! Exact actual physical real-color reflected generator before
AP seam relocation and old Reflect.chord parity factor. The
coefficient is i times literal target −Cγ₃ at the genuine partner,
not the latter matrix alone. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset Complex
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000
variable {B m:Side}
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortOriginalSigmaInverseCoeffEntry432(N:Side)(y x:Site N)(d b:SpinIdx)(a c:Fin 3):
    actualPortOriginalSigmaInverseCoeff432 N ((y,d),(0,a)) (x,b,c)=
      if y=x∧d=b then star (actualPortAdjointLightMajoranaIntertwiner432 c a) else 0:=by
  unfold actualPortOriginalSigmaInverseCoeff432
  rw [Matrix.transpose_apply,Matrix.star_apply]
  change star ((actualPortColorChange432 N actualPortMajoranaColorUnit432).val (x,b,c) (y,d,a))=_
  simp [actualPortColorChange432,actualPortMajoranaColorUnit432,jump_apply,Matrix.kronecker_apply]
  split_ifs <;> simp_all [Matrix.one_apply,eq_comm]

theorem actualPortPhysicalReflectGenPartner432(X:Sheen m B)(x:Site (CSide m B))(b d:SpinIdx)(a c:Fin 3):
    actualPortPhysicalReflectedGenCoeff432 X 3 x b a (YM.CF.Fixed.partnerSite (CSide m B) 3 x,d,c)=
      Complex.I*actualPortTargetMirrorSpin432 d b*(1:Op (Fin 3)) a c:=by
  let N:=CSide m B
  let y:=YM.CF.Fixed.partnerSite N 3 x
  let T:=actualPortTargetMirrorSpin432 d b
  have hT:star T=T:=by
    unfold T
    rw [actualPortTargetMirrorSpinTable432]
    fin_cases b <;> fin_cases d <;> simp
  unfold actualPortPhysicalReflectedGenCoeff432
  dsimp only
  apply Eq.trans _ (show Complex.I*T*(1:Op (Fin 3)) a c=Complex.I*actualPortTargetMirrorSpin432 d b*(1:Op (Fin 3)) a c from rfl)
  calc
    _=∑z:Fin 3,∑p:Fin 3,star (actualPortAdjointLightMajoranaIntertwiner432 a z*
      (-Complex.I*T*Pair.pairing z p))*star (actualPortAdjointLightMajoranaIntertwiner432 c p):=by
      apply Finset.sum_congr rfl
      intro z hz
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single d]
        · simp only [Fin.sum_univ_one]
          apply Finset.sum_congr rfl
          intro p hp
          rw [actualPortOriginalReflectFourierPair432,actualPortOriginalSigmaInverseCoeffEntry432]
          simp [T,y,N]
        · intro f hf hfd
          apply Finset.sum_eq_zero
          intro p hp
          apply Finset.sum_eq_zero
          intro v hv
          have hp0:p=0:=Subsingleton.elim _ _
          subst p
          have hzero:actualPortOriginalSigmaInverseCoeff432 N ((y,f),(0,v)) (y,d,c)=0:=by
            simp [actualPortOriginalSigmaInverseCoeffEntry432,hfd]
          rw [show actualPortOriginalSigmaInverseCoeff432 (CSide m B) ((y,f),(0,v)) (YM.CF.Fixed.partnerSite (CSide m B) 3 x,d,c)=0 from hzero,mul_zero]
        · simp
      · intro v hv hvy
        apply Finset.sum_eq_zero
        intro f hf
        apply Finset.sum_eq_zero
        intro p hp
        apply Finset.sum_eq_zero
        intro z hz
        rw [actualPortOriginalSigmaInverseCoeffLocal432 (CSide m B) _ _ (Ne.symm hvy),mul_zero]
      · simp
    _=Complex.I*T*(∑z:Fin 3,∑p:Fin 3,star (actualPortAdjointLightMajoranaIntertwiner432 a z)*
        Pair.pairing z p*star (actualPortAdjointLightMajoranaIntertwiner432 c p)):=by
      simp only [Finset.mul_sum,star_mul,star_neg,star_star,hT,Complex.star_def,Complex.conj_I,neg_neg]
      apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro p hp
      have h:star (Pair.pairing z p)=Pair.pairing z p:=by
        fin_cases z <;> fin_cases p <;> simp [Pair.pairing]
      rw [show (starRingEnd ℂ) (Pair.pairing z p)=Pair.pairing z p from h]
      ring
    _=Complex.I*T*(1:Op (Fin 3)) a c:=by rw [actualPortReflectColorPair432]
end
end Paper
#print axioms Paper.actualPortOriginalSigmaInverseCoeffEntry432
#print axioms Paper.actualPortPhysicalReflectGenPartner432
