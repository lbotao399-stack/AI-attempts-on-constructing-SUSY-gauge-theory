import ActualPortOriginalReflectClosed432
import ActualPortTargetMirrorSpinTable432
import ActualPortOriginalReflectJEntry432
import ActualPortReflectSpinContraction432
/-! Exact old native time reflection coefficient at its genuine
partner. Finite spin/color table with actual postC and the physical
cut, not an abstract independently chosen J. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1600000
variable {B m:Side}
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortOriginalReflectFourierPair432(X:Sheen m B)(x:Site (CSide m B))(b d:SpinIdx)(c a:Fin 3):
    let N:=CSide m B
    let s:=(Tset N)ᶜ
    let J:=postC X*cutM s
    actualPortNativeReflectFourierCoeff432 s J (YM.CF.Fixed.reflectP N 3)
      ((x,b),(0,c)) ((YM.CF.Fixed.partnerSite N 3 x,d),(0,a))=
      -Complex.I * actualPortTargetMirrorSpin432 d b * Pair.pairing c a:=by
  intro N s J
  let y:=YM.CF.Fixed.partnerSite N 3 x
  have hy:YM.CF.Fixed.partnerSite N 3 y=x:=YM.CF.Fixed.square_partnerSite N 3 x
  rw [actualPortOriginalReflectClosed432]
  change (if ((x,b),(0,c))∈s then -Complex.I*(∑q:Single N,star (J ((x,b),(0,c)) q)*(YM.CF.Fixed.reflectP N 3).val ((y,d),(0,a)) q)
    else -Complex.I*(∑q:Single N,star ((YM.CF.Fixed.reflectP N 3).val q ((x,b),(0,c)))*J q ((y,d),(0,a))))=_
  have hmem:((x,b),(0,c))∈s↔b∉plusHalf:=actualPortOriginalSigmaBasisCut432 N _
  by_cases hb:b∉plusHalf
  · rw [if_pos (hmem.mpr hb)]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · simp only [Fintype.sum_prod_type,Fin.sum_univ_one]
      have hinner(q:SpinIdx):
          (∑p:Fin 3,star (J ((x,b),(0,c)) ((x,q),(0,p)))*
            (YM.CF.Fixed.reflectP N 3).val ((y,d),(0,a)) ((x,q),(0,p)))=
          star (if q∉plusHalf then spinJ b q else 0)* (-(YM.CF.Mir.pin (3:Axis)) d q)*Pair.pairing c a:=by
        rw [Finset.sum_eq_single a]
        · rw [show J ((x,b),(0,c)) ((x,q),(0,a))=
            (if x=x∧q∉plusHalf then spinJ b q*Pair.pairing c a else 0) from actualPortOriginalReflectJEntry432 X _ _,
            actualPortNativeReflectReadoutEntry432,hy]
          have hp:star (Pair.pairing c a)=Pair.pairing c a:=by fin_cases c <;> fin_cases a <;> simp [Pair.pairing]
          by_cases hq:q∉plusHalf
          · simp [hq,hp,Matrix.one_apply,←Matrix.neg_apply];ring
          · simp [hq]
        · intro p hp hpa
          rw [actualPortNativeReflectReadoutEntry432,hy]
          simp [Matrix.one_apply,Ne.symm hpa]
        · simp
      simp_rw [hinner,←Finset.sum_mul]
      rw [actualPortReflectLowerSpin432 b d hb]
      ring
    · intro z hz hzx
      apply Finset.sum_eq_zero
      intro q hq
      apply Finset.sum_eq_zero
      intro p hp
      apply Finset.sum_eq_zero
      intro r hr
      rw [show J ((x,b),(0,c)) ((z,q),(p,r))=0 from actualPortOriginalJLocal432 X _ _ (Ne.symm hzx),star_zero,zero_mul]
    · simp
  · rw [if_neg (fun h=>hb (hmem.mp h))]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y]
    · simp only [Fintype.sum_prod_type,Fin.sum_univ_one]
      have hinner(q:SpinIdx):
          (∑p:Fin 3,star ((YM.CF.Fixed.reflectP N 3).val ((y,q),(0,p)) ((x,b),(0,c)))*
            J ((y,q),(0,p)) ((y,d),(0,a)))=
          star (-(YM.CF.Mir.pin (3:Axis)) q b)*(if d∉plusHalf then spinJ q d else 0)*Pair.pairing c a:=by
        rw [Finset.sum_eq_single c]
        · rw [show J ((y,q),(0,c)) ((y,d),(0,a))=
            (if y=y∧d∉plusHalf then spinJ q d*Pair.pairing c a else 0) from actualPortOriginalReflectJEntry432 X _ _,
            actualPortNativeReflectReadoutEntry432,hy]
          by_cases hd:d∉plusHalf
          · simp [hd,Matrix.one_apply,←Matrix.neg_apply];ring
          · simp [hd]
        · intro p hp hpc
          rw [actualPortNativeReflectReadoutEntry432,hy]
          simp [Matrix.one_apply,hpc]
        · simp
      simp_rw [hinner,←Finset.sum_mul]
      rw [actualPortReflectUpperSpin432 b d (not_not.mp hb)]
      ring
    · intro z hz hzy
      apply Finset.sum_eq_zero
      intro q hq
      apply Finset.sum_eq_zero
      intro p hp
      apply Finset.sum_eq_zero
      intro r hr
      rw [show J ((z,q),(p,r)) ((y,d),(0,a))=0 from actualPortOriginalJLocal432 X _ _ hzy,mul_zero]
    · simp
end
end Paper
#print axioms Paper.actualPortOriginalReflectFourierPair432
