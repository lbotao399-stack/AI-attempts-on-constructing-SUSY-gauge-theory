import ActualPortEmuDressedActualLocalOperator432
/-! The whole actual dressed FC test reads only the raw physical local
plaquette vertices of its word. Common anchor Wilson paths have canceled
in the exact operator equality. This is the gauge-dependence `LocalOn`
part of a possible original local Probe; no Fock support/continuity or
gauge covariance is inferred here. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def actualPortPhysicalWordReadRegion432 {N:Side}(w:List (Site N×ActualPortFieldLight432)):Set (Site (More N)):=
  {y|∃ a∈w,∃ rho sigma:Fin 4,y∈visits (node a.1) (square rho sigma)}

theorem actualPortPhysicalWordStrengthRead432 {N:Side}(w:List (Site N×ActualPortFieldLight432))
    (U V:Bkg (More N))(h:Agrees (actualPortPhysicalWordReadRegion432 w) U V)
    (a:Site N×ActualPortFieldLight432)(ha:a∈w)(rho sigma:Fin 4)(c:Fin 3):
    actualPortTargetStrengthLight432 (actualPortNativeGaugeField432 U) a.1 rho sigma c=
      actualPortTargetStrengthLight432 (actualPortNativeGaugeField432 V) a.1 rho sigma c:=by
  rw [actualPortMarkedStrengthGeometry432,actualPortMarkedStrengthGeometry432]
  unfold actualPortNativeStrengthPauli432
  have he:travel U (node a.1) (square rho sigma)=travel V (node a.1) (square rho sigma):=
    travel_local (node a.1) (square rho sigma) U V fun e hx hy=>
      h e ⟨a,ha,rho,sigma,hx⟩ ⟨a,ha,rho,sigma,hy⟩
  rw [he]

theorem actualPortPhysicalWordPreSigmaLocality432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (w:List (Site N×ActualPortFieldLight432))(U V:Bkg (More N))
    (h:Agrees (actualPortPhysicalWordReadRegion432 w) U V)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ):
    actualPortPhysicalPreSigmaWord432 (actualPortNativeGaugeField432 U) Z w=
      actualPortPhysicalPreSigmaWord432 (actualPortNativeGaugeField432 V) Z w:=by
  unfold actualPortPhysicalPreSigmaWord432
  apply congrArg List.prod
  apply List.map_congr_left
  intro a ha
  apply sum_congr rfl
  intro f hf
  have he:actualPortPhysicalPreSigmaLocal432 (actualPortNativeGaugeField432 U) a.1 f=
      actualPortPhysicalPreSigmaLocal432 (actualPortNativeGaugeField432 V) a.1 f:=by
    cases f with
    | bilinear u=>rfl
    | strength rho sigma b=>
      change (∑ c:Fin 3,actualPortTargetStrengthLight432 (actualPortNativeGaugeField432 U) a.1 rho sigma c • actualPortGrassGen432 (a.1,b,c))=
        (∑ c:Fin 3,actualPortTargetStrengthLight432 (actualPortNativeGaugeField432 V) a.1 rho sigma c • actualPortGrassGen432 (a.1,b,c))
      apply sum_congr rfl
      intro c hc
      rw [actualPortPhysicalWordStrengthRead432 w U V h a ha rho sigma c]
  exact congrArg (fun O:actualPortGrass432 (Tx N (Fin 3))=>Z a.2 f • O) he

variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortPhysicalPreCARTestLocality432(X:Sheen m B)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    LocalOn (actualPortPhysicalWordReadRegion432 w) fun U:Skin m B=>actualPortPhysicalPreCARTest432 X U Z w:=by
  intro U V h
  change actualPortPhysicalPreCARTest432 X U Z w=actualPortPhysicalPreCARTest432 X V Z w
  unfold actualPortPhysicalPreCARTest432
  dsimp only
  rw [actualPortPhysicalWordPreSigmaLocality432 w U V h Z]

theorem actualPortEmuDressedPhysicalLocality432(X:Sheen m B)(o:Site (CSide m B))(t:E)(R:ℝ)(hR:0≤R)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    LocalOn (actualPortPhysicalWordReadRegion432 w) (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w):=by
  intro U V h
  have he:=actualPortPhysicalPreCARTestLocality432 X Z w U V h
  change actualPortPhysicalPreCARTest432 X U Z w=actualPortPhysicalPreCARTest432 X V Z w at he
  rw [actualPortEmuDressedActualLocalOperator432 X o U t R hR ord d Z hZ w,
    actualPortEmuDressedActualLocalOperator432 X o V t R hR ord d Z hZ w,he]
end
end Paper
#print axioms Paper.actualPortPhysicalWordStrengthRead432
#print axioms Paper.actualPortPhysicalWordPreSigmaLocality432
#print axioms Paper.actualPortPhysicalPreCARTestLocality432
#print axioms Paper.actualPortEmuDressedPhysicalLocality432
