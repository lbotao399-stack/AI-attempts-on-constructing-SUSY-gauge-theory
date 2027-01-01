import ActualPortEmuDressedActualLocalOperator432
/-! Exact local CAR form of the physical PRE word, with conjugate
coefficients and ordered product, independent of anchor paths. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1200000

variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

def actualPortPhysicalPreCARLocal432(X:Sheen m B)(U:Skin m B)(x:Site (CSide m B))(f:ActualPortFieldLight432):FC (Single (CSide m B)):=
  let N:=CSide m B
  cc (actualPortNativeReaderAlg432 (Tset N)ᶜ (postC X*cutM (Tset N)ᶜ)
    (actualPortOriginalMarkedRightSupport432 X)
    (actualPortPhysicalToOriginalSigma432 N (actualPortPhysicalPreSigmaLocal432 (actualPortNativeGaugeField432 U) x f)))

theorem actualPortPhysicalPreCARTestExpansion432(X:Sheen m B)(U:Skin m B)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(w:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortPhysicalPreCARTest432 X U Z w=
      (w.map fun a=>∑g,star (Z a.2 g) • actualPortPhysicalPreCARLocal432 X U a.1 g).prod:=by
  induction w with
  | nil=>simp [actualPortPhysicalPreCARTest432,actualPortPhysicalPreSigmaWord432,actualPortPhysicalSigmaOne432]
  | cons a w ih=>
    unfold actualPortPhysicalPreCARTest432 at ih ⊢
    simp only [actualPortPhysicalPreSigmaWord432,List.map_cons,List.prod_cons,
      actualPortPhysicalSigmaMul432,actualPortPhysicalSigmaSum432,actualPortPhysicalSigmaSmul432,map_mul,map_sum,map_smul,
      cc_mul,actualPortCCSum432,cc_smul,actualPortPhysicalPreCARLocal432] at ih ⊢
    rw [ih]

end
end Paper
#print axioms Paper.actualPortPhysicalPreCARTestExpansion432
