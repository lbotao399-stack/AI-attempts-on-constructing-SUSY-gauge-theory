import ActualPortPhysicalReflectedLocalContactCoefficientsDirectTriple432
import ActualPortOriginalPhysicalSigmaLeftInverse432
import ActualPortSeamBerezin432
import ActualPortLocalCoefficientMixGeneric432
/-! Direct and reflected physical local coefficient words, with the
actual fixed Z row mixing and original seam degree. The reflected
family is genuinely signed-path and physical-site-local. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1600000
variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

def actualPortPhysicalDirectLocCoeffs432 {N:Side}(V:TargetNativeGaugeField (N*2))(x:Site N):
    ActualPortFieldLight432→ActualPortLocalPolyCoeff432
  | .strength rho sigma b=>
    ⟨fun p=>if p.1=b then actualPortTargetStrengthLight432 V x rho sigma p.2 else 0,fun _ _=>0⟩
  | .bilinear upper=>
    ⟨fun _=>0,fun p q=>if p.2=q.2 then actualPortBilinearSpin432 upper p.1 q.1 else 0⟩

theorem actualPortPhysicalDirectLocCoeffsExact432 {N:Side}[LinearOrder (AuxTx432 N)]
    (V:TargetNativeGaugeField (N*2))(x:Site N)(f:ActualPortFieldLight432):
    actualPortPhysicalPreSigmaLocal432 V x f=
      actualPortGeneralPreSigmaLocal432 x (actualPortPhysicalDirectLocCoeffs432 V x f):=by
  cases f with
  | strength rho sigma b=>
    simp only [actualPortPhysicalPreSigmaLocal432,actualPortGeneralPreSigmaLocal432,actualPortPhysicalDirectLocCoeffs432,
      zero_smul,Finset.sum_const_zero,add_zero,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · simp
    · intro s hs hsb;simp [hsb]
    · simp
  | bilinear upper=>
    simp only [actualPortPhysicalPreSigmaLocal432,actualPortGeneralPreSigmaLocal432,actualPortPhysicalDirectLocCoeffs432,
      zero_smul,Finset.sum_const_zero,zero_add,ite_smul]
    exact actualPortDiagonalColorSumGeneric432
      (fun (a b:SpinIdx)(c d:Fin 3)=>actualPortBilinearSpin432 upper a b •
        (actualPortGrassGen432 (x,a,c)*actualPortGrassGen432 (x,b,d)))

def actualPortMixedLocalCoeffs432(K:ActualPortFieldLight432→ActualPortLocalPolyCoeff432)(z:ActualPortFieldLight432→ℂ):
    ActualPortLocalPolyCoeff432:=
  ⟨fun p=>∑f,z f*(K f).linear p,fun p q=>∑f,z f*(K f).quadratic p q⟩

theorem actualPortMixedLocalCoeffsExact432 {N:Side}[LinearOrder (AuxTx432 N)]
    (x:Site N)(K:ActualPortFieldLight432→ActualPortLocalPolyCoeff432)(z:ActualPortFieldLight432→ℂ):
    actualPortGeneralPreSigmaLocal432 x (actualPortMixedLocalCoeffs432 K z)=
      ∑f,z f • actualPortGeneralPreSigmaLocal432 x (K f):=by
  exact actualPortLocalCoefficientMixGeneric432
    (E:=actualPortGrass432 (AuxTx432 N)) z (fun f p=>(K f).linear p) (fun f p q=>(K f).quadratic p q)
    (fun p=>actualPortGrassGen432 (x,p.1,p.2))
    (fun p q=>actualPortGrassGen432 (x,p.1,p.2)*actualPortGrassGen432 (x,q.1,q.2))

def actualPortPhysicalReflectedMixedCoeffs432(X:Sheen m B)(U:Skin m B)(i:Axis)(x:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(f:ActualPortFieldLight432):ActualPortLocalPolyCoeff432:=
  actualPortMixedLocalCoeffs432 (actualPortPhysicalReflectedLocCoeffs432 X U i x) (fun g=>star (Z f g))

def actualPortPhysicalDirectMixedCoeffs432 {N:Side}(V:TargetNativeGaugeField (N*2))(x:Site N)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(f:ActualPortFieldLight432):ActualPortLocalPolyCoeff432:=
  actualPortMixedLocalCoeffs432 (actualPortPhysicalDirectLocCoeffs432 V x) (Z f)

theorem actualPortPhysicalReflectedMixedCoeffsExact432(X:Sheen m B)(U:Skin m B)(i:Axis)(x:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(f:ActualPortFieldLight432):
    actualPortOriginalToPhysicalSigma432 (CSide m B) (∑g,star (Z f g) • actualPortPhysicalReflectedSigmaLocal432 X U i x g)=
      actualPortGeneralPreSigmaLocal432 (YM.CF.Fixed.partnerSite (CSide m B) i x)
        (actualPortPhysicalReflectedMixedCoeffs432 X U i x Z f):=by
  rw [actualPortPhysicalReflectedMixedCoeffs432,actualPortMixedLocalCoeffsExact432]
  simp only [actualPortOriginalToPhysicalSigmaSum432,actualPortOriginalToPhysicalSigmaSmul432,actualPortPhysicalReflectedLocalCoeffsExact432]

theorem actualPortPhysicalDirectMixedCoeffsExact432 {N:Side}[LinearOrder (AuxTx432 N)]
    (V:TargetNativeGaugeField (N*2))(x:Site N)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(f:ActualPortFieldLight432):
    (∑g,Z f g • actualPortPhysicalPreSigmaLocal432 V x g)=
      actualPortGeneralPreSigmaLocal432 x (actualPortPhysicalDirectMixedCoeffs432 V x Z f):=by
  rw [actualPortPhysicalDirectMixedCoeffs432,actualPortMixedLocalCoeffsExact432]
  simp only [actualPortPhysicalDirectLocCoeffsExact432]

def actualPortSeamLocalCoeffs432 {N:Side}(d x:Site N)(D:ActualPortLocalPolyCoeff432):ActualPortLocalPolyCoeff432:=
  ⟨fun p=>actualPortSeamSiteSign432 d x*D.linear p,D.quadratic⟩
theorem actualPortSeamLocalCoeffsExact432 {N:Side}[LinearOrder (AuxTx432 N)](d x:Site N)(D:ActualPortLocalPolyCoeff432):
    ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin' (actualPortGeneralPreSigmaLocal432 x D)=
      actualPortGeneralPreSigmaLocal432 x (actualPortSeamLocalCoeffs432 d x D):=by
  simp only [actualPortGeneralPreSigmaLocal432,actualPortSeamLocalCoeffs432,map_add,map_sum,map_smul,map_mul,
    actualPortSeamGenerator432,smul_smul,smul_mul_smul_comm,←pow_two,actualPortSeamSiteSignSquare432,one_smul,mul_comm]
  simp only [pow_two,actualPortSeamSiteSignSquare432 (N:=N),one_mul]
end
end Paper
#print axioms Paper.actualPortPhysicalDirectLocCoeffsExact432
#print axioms Paper.actualPortMixedLocalCoeffsExact432
#print axioms Paper.actualPortPhysicalReflectedMixedCoeffsExact432
#print axioms Paper.actualPortPhysicalDirectMixedCoeffsExact432
#print axioms Paper.actualPortSeamLocalCoeffsExact432
