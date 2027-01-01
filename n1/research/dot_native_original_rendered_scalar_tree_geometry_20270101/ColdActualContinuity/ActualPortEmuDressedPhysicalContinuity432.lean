import ActualPortEmuDressedPhysicalLocality432
import ActualPortPhysicalPreCARExpansion432
/-! Continuity of the exact whole old weighted FC test in the raw native
physical gauge field. It follows from the direct local PRE CAR expansion,
not from an arbitrary selector or a bound on long anchor paths. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1200000

theorem actualPortPhysicalStrengthContinuous432 {N:Side}(x:Site N)(rho sigma:Fin 4)(a:Fin 3):
    Continuous (fun U:Bkg (More N)=>actualPortTargetStrengthLight432 (actualPortNativeGaugeField432 U) x rho sigma a):=by
  simp_rw [actualPortMarkedStrengthGeometry432]
  unfold actualPortNativeStrengthPauli432 Matrix.trace
  have h:Continuous (fun U:Bkg (More N)=>SU.fund (travel U (node x) (square rho sigma))):=
    SU.fund_cont.comp (YM.Wilson.continuous_travel (G:=SU.group) _ _)
  have hm:Continuous (fun U:Bkg (More N)=>actualPortTargetPauli432 a * SU.fund (travel U (node x) (square rho sigma))):=
    continuous_const.mul h
  exact (continuous_finset_sum _ fun i _=>hm.matrix_elem i i).div_const _

variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortPhysicalPreCARLocalContinuous432(X:Sheen m B)(x:Site (CSide m B))(f:ActualPortFieldLight432):
    Continuous (fun U:Skin m B=>actualPortPhysicalPreCARLocal432 X U x f):=by
  cases f with
  | bilinear b=>
    change Continuous (fun _ : Skin m B=>actualPortPhysicalPreCARLocal432 X 1 x (.bilinear b))
    exact continuous_const
  | strength rho sigma alpha=>
    unfold actualPortPhysicalPreCARLocal432 actualPortPhysicalPreSigmaLocal432
    simp only [actualPortPhysicalSigmaSum432,actualPortPhysicalSigmaSmul432,map_sum,map_smul,actualPortCCSum432,cc_smul]
    exact continuous_finset_sum _ fun c _=> ((actualPortPhysicalStrengthContinuous432 x rho sigma c).star).smul continuous_const

theorem actualPortPhysicalPreCARMixedContinuous432(X:Sheen m B)(x:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(f:ActualPortFieldLight432):
    Continuous (fun U:Skin m B=>∑g,star (Z f g) • actualPortPhysicalPreCARLocal432 X U x g):=by
  exact continuous_finset_sum _ fun g _=>
    (continuous_const (y:=star (Z f g))).smul (actualPortPhysicalPreCARLocalContinuous432 X x g)

theorem actualPortPhysicalPreCARTestContinuous432(X:Sheen m B)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    Continuous (fun U:Skin m B=>actualPortPhysicalPreCARTest432 X U Z w):=by
  simp_rw [actualPortPhysicalPreCARTestExpansion432]
  induction w with
  | nil=>simpa using (continuous_const (y:=(1:FC (Single (CSide m B)))))
  | cons a w ih=>
    simp only [List.map_cons,List.prod_cons]
    exact (actualPortPhysicalPreCARMixedContinuous432 X a.1 Z a.2).mul ih

theorem actualPortEmuDressedPhysicalContinuous432(X:Sheen m B)(o:Site (CSide m B))(t:E)(R:ℝ)(hR:0≤R)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    Continuous (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w):=by
  rw [show actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w=(fun U:Skin m B=>
    (star ((w.map fun a=>actualPortSeamFieldSign432 d a.1 a.2).prod)*star (actualPortEmuReaderScale432 o R w)) •
        actualPortPhysicalPreCARTest432 X U Z w) from funext fun U=>actualPortEmuDressedActualLocalOperator432 X o U t R hR ord d Z hZ w]
  exact (continuous_const (y:=star ((w.map fun a=>actualPortSeamFieldSign432 d a.1 a.2).prod)*star (actualPortEmuReaderScale432 o R w))).smul (actualPortPhysicalPreCARTestContinuous432 X Z w)
end
end Paper
#print axioms Paper.actualPortPhysicalStrengthContinuous432
#print axioms Paper.actualPortPhysicalPreCARLocalContinuous432
#print axioms Paper.actualPortPhysicalPreCARMixedContinuous432
#print axioms Paper.actualPortPhysicalPreCARTestContinuous432
#print axioms Paper.actualPortEmuDressedPhysicalContinuous432
