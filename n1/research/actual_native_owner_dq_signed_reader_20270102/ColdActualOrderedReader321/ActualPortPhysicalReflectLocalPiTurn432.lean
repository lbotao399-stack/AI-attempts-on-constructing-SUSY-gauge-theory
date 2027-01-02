import ActualPortPhysicalReflectedCoeffMap432
import ActualPortPhysicalReflectGeneratorSeam432
import ActualPortPhysicalPreSigmaWord432
import ActualPortPhysicalStrengthReflectedPath432
import ActualPortSeamMarkedFields432
/-! Literal local PRE strength and bilinear after BOTH selected AP
seam factors. The strength uses the true reflected SIGNED square
of the original raw links (not a forward substitute) and acquires
-i times target reversing mirror. The quadratic local word has the
two signs and reversal accounted exactly, so its phase is one. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset Complex
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1100000
variable {B m:Side}
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]

theorem actualPortPhysicalReflectLocalStrengthPhase432(X:Sheen m B)(U:Skin m B)
    (x:Site (CSide m B))(rho sigma:Axis)(b:SpinIdx)
    (hx:(CSide m B).val/2<(x 3).val∨(CSide m B).val/2<((YM.CF.Fixed.partnerSite (CSide m B) 3 x) 3).val)
    {θ:actualPortGrass432 (Tx (CSide m B) (Fin 3))→actualPortGrass432 (Tx (CSide m B) (Fin 3))}
    (h:actualPortTargetIsMirror432 θ):
    let N:=CSide m B
    let d:Site N:=fun _=>((N.val/2:ℕ):ZMod N.val)
    star (actualPortSeamFieldSign432 d x (.strength rho sigma b)) •
      ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
        (actualPortOriginalToPhysicalSigma432 N
          (actualPortPhysicalReflectedSigmaLocal432 X U 3 x (.strength rho sigma b)))=
      (-Complex.I) • θ (actualPortPhysicalPreSigmaLocal432
        (actualPortNativeGaugeField432 (YM.CF.Fixed.reflConfig N 3 U)) x (.strength rho sigma b)):=by
  intro N d
  unfold actualPortPhysicalReflectedSigmaLocal432 actualPortPhysicalPreSigmaLocal432 actualPortSeamFieldSign432
  rw [actualPortTargetMirrorSum432 h]
  simp only [actualPortFieldOdd432,if_true,actualPortOriginalToPhysicalSigmaSum432,actualPortOriginalToPhysicalSigmaSmul432,
    map_sum,map_smul,Finset.smul_sum,h.smul,actualPortPhysicalReflectedStrengthPath432]
  apply Finset.sum_congr rfl
  intro a ha
  rw [smul_comm (star (actualPortSeamSiteSign432 d x))]
  rw [actualPortPhysicalReflectGeneratorSeam432 X x b a hx h]
  rw [smul_comm]

theorem actualPortTargetMirrorTwoGenSwap432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}
    (h:actualPortTargetIsMirror432 θ)(i k:Tx N (Fin 3)):
    -(θ (actualPortGrassGen432 i)*θ (actualPortGrassGen432 k))=
      θ (actualPortGrassGen432 i*actualPortGrassGen432 k):=by
  rw [h.mul]
  have he:actualPortGrassGen432 i*actualPortGrassGen432 k+
      actualPortGrassGen432 k*actualPortGrassGen432 i=0:=by
    unfold actualPortGrassGen432
    exact ExteriorAlgebra.ι_add_mul_swap (R:=ℂ) _ _
  have hz:=congrArg θ he
  rw [h.add,h.mul,h.mul,actualPortTargetMirrorZero432 h] at hz
  exact (eq_neg_of_add_eq_zero_left hz).symm
end
end Paper
#print axioms Paper.actualPortPhysicalReflectLocalStrengthPhase432
#print axioms Paper.actualPortTargetMirrorTwoGenSwap432
