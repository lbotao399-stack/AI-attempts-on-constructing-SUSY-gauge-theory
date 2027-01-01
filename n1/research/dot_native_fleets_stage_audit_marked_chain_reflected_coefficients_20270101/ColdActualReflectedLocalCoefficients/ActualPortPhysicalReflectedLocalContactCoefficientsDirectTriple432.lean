import ActualPortPhysicalReflectedSigmaCoefficients432
import ActualPortPhysicalReflectedCoeffMap432
import ActualPortLocalCoeffQuadraticCollect432
import ActualPortQuadraticFiniteCollectTriple432
import ActualPortAuxGeneralLocalOrdinary432
/-! Actual reflected physical local polynomial expressed in the
generalized local linear/quadratic coefficient roster. The physical
partner site and signed plaquette coefficients are literal; no
unregistered ambient coefficient or local contact is supplied. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1600000
variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

def actualPortPhysicalReflectedLocGenCoeff432(X:Sheen m B)(i:Axis)(x:Site (CSide m B))(b:SpinIdx)(a:Fin 3)
    (p:ActualPortLocalIndex432):ℂ:=
  actualPortPhysicalReflectedGenCoeff432 X i x b a (YM.CF.Fixed.partnerSite (CSide m B) i x,p.1,p.2)

def actualPortPhysicalReflectedLocCoeffs432(X:Sheen m B)(U:Skin m B)(i:Axis)(x:Site (CSide m B)):
    ActualPortFieldLight432→ActualPortLocalPolyCoeff432
  | .strength rho sigma b=>
    ⟨fun p=>∑a:Fin 3,star (actualPortPhysicalSignedStrength432 U (YM.CF.Fixed.partnerSite (CSide m B) i x)
      ((square rho sigma).map (·.rotate (Signed.mirror i))) a) * actualPortPhysicalReflectedLocGenCoeff432 X i x b a p,
      fun _ _=>0⟩
  | .bilinear upper=>
    ⟨fun _=>0,
      fun p q=>∑h:SpinIdx×SpinIdx×Fin 3,star (actualPortBilinearSpin432 upper h.1 h.2.1) *
        actualPortPhysicalReflectedLocGenCoeff432 X i x h.1 h.2.2 p *
        actualPortPhysicalReflectedLocGenCoeff432 X i x h.2.1 h.2.2 q⟩

theorem actualPortPhysicalReflectedLocalCoeffsExact432(X:Sheen m B)(U:Skin m B)(i:Axis)(x:Site (CSide m B))(f:ActualPortFieldLight432):
    actualPortOriginalToPhysicalSigma432 (CSide m B) (actualPortPhysicalReflectedSigmaLocal432 X U i x f)=
      actualPortGeneralPreSigmaLocal432 (YM.CF.Fixed.partnerSite (CSide m B) i x) (actualPortPhysicalReflectedLocCoeffs432 X U i x f):=by
  let y:=YM.CF.Fixed.partnerSite (CSide m B) i x
  cases f with
  | strength rho sigma b=>
    simp only [actualPortPhysicalReflectedSigmaLocal432,actualPortOriginalToPhysicalSigmaSum432,
      actualPortOriginalToPhysicalSigmaSmul432,actualPortPhysicalReflectedSigmaGenLocalPhysical432,
      actualPortPhysicalReflectedLocCoeffs432,actualPortGeneralPreSigmaLocal432,actualPortPhysicalReflectedLocGenCoeff432,
      zero_smul,Finset.sum_const_zero,add_zero,Finset.smul_sum,smul_smul,Finset.sum_smul]
    exact Finset.sum_comm
  | bilinear upper=>
    simp only [actualPortPhysicalReflectedSigmaLocal432,actualPortOriginalToPhysicalSigmaSum432,
      actualPortOriginalToPhysicalSigmaSmul432,actualPortOriginalToPhysicalSigmaMul432,
      actualPortPhysicalReflectedSigmaGenLocalPhysical432,
      actualPortPhysicalReflectedLocCoeffs432,actualPortGeneralPreSigmaLocal432,actualPortPhysicalReflectedLocGenCoeff432,
      zero_smul,Finset.sum_const_zero,zero_add,Finset.smul_sum]
    exact actualPortQuadraticFiniteCollectTriple432
      (E:=actualPortGrass432 (Tx (CSide m B) (Fin 3)))
      (fun h:SpinIdx×SpinIdx×Fin 3=>star (actualPortBilinearSpin432 upper h.1 h.2.1))
      (fun h (p:ActualPortLocalIndex432)=>actualPortPhysicalReflectedGenCoeff432 X i x h.1 h.2.2 (y,p.1,p.2))
      (fun h (p:ActualPortLocalIndex432)=>actualPortPhysicalReflectedGenCoeff432 X i x h.2.1 h.2.2 (y,p.1,p.2))
      (fun p=>actualPortGrassGen432 (y,p.1,p.2)) (fun q=>actualPortGrassGen432 (y,q.1,q.2))
end
end Paper
#print axioms Paper.actualPortPhysicalReflectedLocalCoeffsExact432
