import ActualPortPhysicalPreCARFine432
import ActualPortEmuPhysicalReadRoster432
import YM.CF.Fixed.OneParticle
/-! Literal original Fixed.matterRegion receives the exact physical
FC word Fine proof. This is actual original support/parity, not a
different coordinate roster. No gauge covariance is asserted. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.CF.Reed Matrix Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 800000
variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortPhysicalWordNodeRead432 {N:Side}(w:List (Site N×ActualPortFieldLight432))
    (a:Site N×ActualPortFieldLight432)(ha:a∈w):
    node a.1 ∈ actualPortPhysicalWordReadFinset432 w:=by
  have hr:node a.1∈actualPortPhysicalWordReadRegion432 w:=by
    exact ⟨a,ha,0,0,by simp [square,visits]⟩
  rw [actualPortPhysicalWordReadRegionFinset432] at hr
  exact hr

theorem actualPortEmuDressedOriginalMatterSupport432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)(hR:0≤R)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    Fine (YM.CF.Fixed.upperIndices (CSide m B))
      (YM.CF.Fixed.matterRegion (CSide m B) (actualPortPhysicalWordReadFinset432 w))
      (actualPortPhysicalWordParity432 w) (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w U):=by
  rw [←YM.CF.Fixed.Tset_upperIndices]
  apply actualPortEmuDressedPhysicalFine432 X o U t R hR ord d Z hZ w
  intro a ha r hr
  rw [YM.CF.Fixed.mem_matterRegion,hr]
  exact actualPortPhysicalWordNodeRead432 w a ha
end
end Paper
#print axioms Paper.actualPortPhysicalWordNodeRead432
#print axioms Paper.actualPortEmuDressedOriginalMatterSupport432
