import ActualPortPhysicalReflectLocalBilinearPhase432
/-! Actual fixed Z same-parity mixture of original reflected PRE
fields. Every same-row component has the same actual selected seam
and degree phase; coefficients are conjugated exactly once by
target IsMirror. No independent source renormalization. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset Complex
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000
variable {B m:Side}
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]

def actualPortPhysicalLocalMirrorPhase432(l:ActualPortFieldLight432):ℂ:=
  if actualPortFieldOdd432 l then -Complex.I else 1

theorem actualPortPhysicalReflectLocalPhase432(X:Sheen m B)(U:Skin m B)
    (x:Site (CSide m B))(l:ActualPortFieldLight432)
    (hx:(CSide m B).val/2<(x 3).val∨(CSide m B).val/2<((YM.CF.Fixed.partnerSite (CSide m B) 3 x) 3).val)
    {θ:actualPortGrass432 (Tx (CSide m B) (Fin 3))→actualPortGrass432 (Tx (CSide m B) (Fin 3))}
    (h:actualPortTargetIsMirror432 θ):
    let N:=CSide m B
    let d:Site N:=fun _=>((N.val/2:ℕ):ZMod N.val)
    star (actualPortSeamFieldSign432 d x l) •
      ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
        (actualPortOriginalToPhysicalSigma432 N (actualPortPhysicalReflectedSigmaLocal432 X U 3 x l))=
      actualPortPhysicalLocalMirrorPhase432 l •
        θ (actualPortPhysicalPreSigmaLocal432 (actualPortNativeGaugeField432 (YM.CF.Fixed.reflConfig N 3 U)) x l):=by
  intro N d
  cases l with
  | strength rho sigma b=>exact actualPortPhysicalReflectLocalStrengthPhase432 X U x rho sigma b hx h
  | bilinear u=>
    simp only [actualPortSeamFieldSign432,actualPortPhysicalLocalMirrorPhase432,actualPortFieldOdd432,
      Bool.false_eq_true,if_false,star_one,one_smul]
    exact actualPortPhysicalReflectLocalBilinearPhase432 X U x u hx h

theorem actualPortPhysicalReflectLocalMixedPhase432(X:Sheen m B)(U:Skin m B)
    (x:Site (CSide m B))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀l g,actualPortFieldOdd432 l≠actualPortFieldOdd432 g→Z l g=0)
    (l:ActualPortFieldLight432)
    (hx:(CSide m B).val/2<(x 3).val∨(CSide m B).val/2<((YM.CF.Fixed.partnerSite (CSide m B) 3 x) 3).val)
    {θ:actualPortGrass432 (Tx (CSide m B) (Fin 3))→actualPortGrass432 (Tx (CSide m B) (Fin 3))}
    (h:actualPortTargetIsMirror432 θ):
    let N:=CSide m B
    let d:Site N:=fun _=>((N.val/2:ℕ):ZMod N.val)
    star (actualPortSeamFieldSign432 d x l) •
      ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
        (actualPortOriginalToPhysicalSigma432 N
          (∑g,star (Z l g) • actualPortPhysicalReflectedSigmaLocal432 X U 3 x g))=
      actualPortPhysicalLocalMirrorPhase432 l •
        θ (∑g,Z l g • actualPortPhysicalPreSigmaLocal432
          (actualPortNativeGaugeField432 (YM.CF.Fixed.reflConfig N 3 U)) x g):=by
  intro N d
  rw [actualPortTargetMirrorSum432 h]
  simp only [actualPortOriginalToPhysicalSigmaSum432,actualPortOriginalToPhysicalSigmaSmul432,
    map_sum,map_smul,Finset.smul_sum,h.smul]
  apply Finset.sum_congr rfl
  intro g hg
  by_cases he:actualPortFieldOdd432 l=actualPortFieldOdd432 g
  · have hsign:actualPortSeamFieldSign432 d x l=actualPortSeamFieldSign432 d x g:=by
      simp [actualPortSeamFieldSign432,he]
    have hp:actualPortPhysicalLocalMirrorPhase432 l=actualPortPhysicalLocalMirrorPhase432 g:=by
      simp [actualPortPhysicalLocalMirrorPhase432,he]
    rw [hsign,hp,smul_comm (star (actualPortSeamFieldSign432 d x g)),
      actualPortPhysicalReflectLocalPhase432 X U x g hx h,smul_comm]
  · simp [hZ l g he]
end
end Paper
#print axioms Paper.actualPortPhysicalReflectLocalPhase432
#print axioms Paper.actualPortPhysicalReflectLocalMixedPhase432
