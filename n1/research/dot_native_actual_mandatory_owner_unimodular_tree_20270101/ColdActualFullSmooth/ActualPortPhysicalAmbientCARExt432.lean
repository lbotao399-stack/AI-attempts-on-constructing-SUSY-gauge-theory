import ActualPortPhysicalAmbientStrength432
import ActualPortPhysicalPreCARExpansion432
/-! Real smooth ambient extension of the exact physical PRE CAR word.
All bilinear coefficients and CAR matrices are fixed; raw strength
coefficients are the exact quartic ambient polynomial. This does not
assert period-uniform derivative estimates or a renormalized limit. -/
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

def actualPortPhysicalCARGenCoeff432(X:Sheen m B)(x:Site (CSide m B))(b:SpinIdx)(a:Fin 3):FC (Single (CSide m B)):=
  let N:=CSide m B
  cc (actualPortNativeReaderAlg432 (Tset N)ᶜ (postC X*cutM (Tset N)ᶜ)
    (actualPortOriginalMarkedRightSupport432 X)
    (actualPortPhysicalToOriginalSigma432 N (actualPortGrassGen432 (x,b,a))))

theorem actualPortPhysicalPreCARLocalStrength432(X:Sheen m B)(U:Skin m B)(x:Site (CSide m B))(rho sigma b:Fin 4):
    actualPortPhysicalPreCARLocal432 X U x (.strength rho sigma b)=
      ∑a:Fin 3,star (actualPortTargetStrengthLight432 (actualPortNativeGaugeField432 U) x rho sigma a) •
        actualPortPhysicalCARGenCoeff432 X x b a:=by
  unfold actualPortPhysicalPreCARLocal432 actualPortPhysicalPreSigmaLocal432 actualPortPhysicalCARGenCoeff432
  simp only [actualPortPhysicalSigmaSum432,actualPortPhysicalSigmaSmul432,map_sum,map_smul,actualPortCCSum432,cc_smul]

def actualPortAmbientCARLocal432(X:Sheen m B)(A:actualPortAmbientPhysicalLinks432 (CSide m B))(x:Site (CSide m B)):
    ActualPortFieldLight432→FC (Single (CSide m B))
  | .bilinear u=>actualPortPhysicalPreCARLocal432 X 1 x (.bilinear u)
  | .strength rho sigma b=>∑a:Fin 3,star (actualPortAmbientPhysicalStrength432 A x rho sigma a) •
      actualPortPhysicalCARGenCoeff432 X x b a

theorem actualPortAmbientCARLocalRebind432(X:Sheen m B)(U:Skin m B)(x:Site (CSide m B))(f:ActualPortFieldLight432):
    actualPortAmbientCARLocal432 X (fun e=>SU.fund (U e)) x f=actualPortPhysicalPreCARLocal432 X U x f:=by
  cases f with
  | bilinear u=>rfl
  | strength rho sigma b=>
    rw [actualPortPhysicalPreCARLocalStrength432]
    simp only [actualPortAmbientCARLocal432,←actualPortPhysicalStrengthAmbientRebind432]

theorem actualPortAmbientCARLocalSmooth432(X:Sheen m B)(x:Site (CSide m B))(f:ActualPortFieldLight432):
    ContDiff ℝ ⊤ (fun A:actualPortAmbientPhysicalLinks432 (CSide m B)=>actualPortAmbientCARLocal432 X A x f):=by
  cases f with
  | bilinear u=>exact contDiff_const
  | strength rho sigma b=>
    simp only [actualPortAmbientCARLocal432]
    apply ContDiff.sum
    intro a ha
    exact ((Complex.conjCLE.contDiff.comp (actualPortAmbientPhysicalStrengthSmooth432 x rho sigma a))).smul contDiff_const

def actualPortAmbientCARWord432(X:Sheen m B)(A:actualPortAmbientPhysicalLinks432 (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(w:List (Site (CSide m B)×ActualPortFieldLight432)):FC (Single (CSide m B)):=
  (w.map fun e=>∑g,star (Z e.2 g) • actualPortAmbientCARLocal432 X A e.1 g).prod

theorem actualPortAmbientCARWordRebind432(X:Sheen m B)(U:Skin m B)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(w:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortAmbientCARWord432 X (fun e=>SU.fund (U e)) Z w=actualPortPhysicalPreCARTest432 X U Z w:=by
  rw [actualPortPhysicalPreCARTestExpansion432]
  simp only [actualPortAmbientCARWord432,actualPortAmbientCARLocalRebind432]

theorem actualPortAmbientCARWordSmooth432(X:Sheen m B)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    ContDiff ℝ ⊤ (fun A:actualPortAmbientPhysicalLinks432 (CSide m B)=>actualPortAmbientCARWord432 X A Z w):=by
  induction w with
  | nil=>exact contDiff_const
  | cons e w ih=>
    change ContDiff ℝ ⊤ (fun A:actualPortAmbientPhysicalLinks432 (CSide m B)=>
      (∑g,star (Z e.2 g) • actualPortAmbientCARLocal432 X A e.1 g)*actualPortAmbientCARWord432 X A Z w)
    apply ContDiff.mul _ ih
    apply ContDiff.sum
    intro g hg
    exact (contDiff_const (c:=(star (Z e.2 g):ℂ))).smul (actualPortAmbientCARLocalSmooth432 X e.1 g)
end
end Paper
#print axioms Paper.actualPortPhysicalPreCARLocalStrength432
#print axioms Paper.actualPortAmbientCARLocalRebind432
#print axioms Paper.actualPortAmbientCARLocalSmooth432
#print axioms Paper.actualPortAmbientCARWordRebind432
#print axioms Paper.actualPortAmbientCARWordSmooth432
