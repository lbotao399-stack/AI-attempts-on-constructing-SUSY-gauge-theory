import ActualPortPhysicalReflectLocalPiTurn432
/-! Exact original local quadratic PRE bilinear after selected AP
relocation: no odd input sign, two local generator phases square to
-1, exactly canceled by exterior anti-reversal of target IsMirror.
This is PRE (no extra local -6 ordinary contact). -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset Complex
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000
variable {B m:Side}
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]

theorem actualPortPhysicalReflectGenProductPhase432(X:Sheen m B)(x:Site (CSide m B))(b c:SpinIdx)(a:Fin 3)
    (hx:(CSide m B).val/2<(x 3).val∨(CSide m B).val/2<((YM.CF.Fixed.partnerSite (CSide m B) 3 x) 3).val)
    {θ:actualPortGrass432 (Tx (CSide m B) (Fin 3))→actualPortGrass432 (Tx (CSide m B) (Fin 3))}
    (h:actualPortTargetIsMirror432 θ):
    let N:=CSide m B
    let d:Site N:=fun _=>((N.val/2:ℕ):ZMod N.val)
    ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
      (actualPortOriginalToPhysicalSigma432 N
        (actualPortPhysicalReflectedSigmaGen432 X 3 x b a*actualPortPhysicalReflectedSigmaGen432 X 3 x c a))=
      θ (actualPortGrassGen432 (x,b,a)*actualPortGrassGen432 (x,c,a)):=by
  intro N d
  rw [actualPortOriginalToPhysicalSigmaMul432,map_mul]
  let M:=ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
  let G (b:SpinIdx):=M (actualPortOriginalToPhysicalSigma432 N (actualPortPhysicalReflectedSigmaGen432 X 3 x b a))
  let s:=star (actualPortSeamSiteSign432 d x)
  have hsq:s*s=1:=by unfold s;rw [actualPortReflectSeamSignReal432,actualPortSeamSiteSignSquare432]
  have hp (b:SpinIdx):s • G b=(-Complex.I) • θ (actualPortGrassGen432 (x,b,a)):=
    actualPortPhysicalReflectGeneratorSeam432 X x b a hx h
  change G b*G c=_
  calc
    _=(s • G b)*(s • G c):=by rw [smul_mul_smul_comm,hsq,one_smul]
    _=(-1:ℂ) • (θ (actualPortGrassGen432 (x,b,a))*θ (actualPortGrassGen432 (x,c,a))):=by
      rw [hp,hp,smul_mul_smul_comm]
      congr 1
      rw [neg_mul_neg,Complex.I_mul_I]
    _=_:=by rw [neg_one_smul,actualPortTargetMirrorTwoGenSwap432 h]

theorem actualPortPhysicalReflectLocalBilinearPhase432(X:Sheen m B)(U:Skin m B)
    (x:Site (CSide m B))(upper:Bool)
    (hx:(CSide m B).val/2<(x 3).val∨(CSide m B).val/2<((YM.CF.Fixed.partnerSite (CSide m B) 3 x) 3).val)
    {θ:actualPortGrass432 (Tx (CSide m B) (Fin 3))→actualPortGrass432 (Tx (CSide m B) (Fin 3))}
    (h:actualPortTargetIsMirror432 θ):
    let N:=CSide m B
    let d:Site N:=fun _=>((N.val/2:ℕ):ZMod N.val)
    ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
      (actualPortOriginalToPhysicalSigma432 N
        (actualPortPhysicalReflectedSigmaLocal432 X U 3 x (.bilinear upper)))=
      θ (actualPortPhysicalPreSigmaLocal432
        (actualPortNativeGaugeField432 (YM.CF.Fixed.reflConfig N 3 U)) x (.bilinear upper)):=by
  intro N d
  unfold actualPortPhysicalReflectedSigmaLocal432 actualPortPhysicalPreSigmaLocal432
  simp only [actualPortOriginalToPhysicalSigmaSum432,actualPortOriginalToPhysicalSigmaSmul432,map_sum,map_smul,
    actualPortTargetMirrorSum432 h,h.smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro a ha
  rw [actualPortPhysicalReflectGenProductPhase432 X x b c a hx h]
end
end Paper
#print axioms Paper.actualPortPhysicalReflectGenProductPhase432
#print axioms Paper.actualPortPhysicalReflectLocalBilinearPhase432
