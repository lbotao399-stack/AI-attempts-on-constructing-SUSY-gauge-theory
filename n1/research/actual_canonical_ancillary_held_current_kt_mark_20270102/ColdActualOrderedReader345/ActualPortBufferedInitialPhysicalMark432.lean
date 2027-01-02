import ActualBufferedMarkSupport432
import ActualPortEmuDressedOriginalInRegion432
/-! Literal initial original PRE word as actual Buffered.Mark on
the two raw/realized fields, ignoring no original raw dependency.
Exact gauge read roster and same matter mode roster, all parities. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Skye YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.CF.Buffered YM.CF.Window YM.RG YM.Push.SectorMeasure Matrix Finset
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 800000

theorem actualPortBufferedMatterRegion432(N:Side)(S:Support (More N)):
    YM.CF.Fixed.matterRegion N S=YM.CF.Buffered.modesIn N S:=by
  ext i
  rw [YM.CF.Fixed.mem_matterRegion,YM.CF.Buffered.modes_at]

theorem actualPortBufferedInitialPhysicalMark432 {B m:Side}
    [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
    (X:Sheen m B)(o:Site (CSide m B))(t:E)(R:ℝ)(hR:0≤R)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    AtSupport (actualPortPhysicalWordParity432 w) (actualPortPhysicalWordReadFinset432 w)
      (toMark (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w)):=by
  have h:=actualPortEmuDressedOriginalInRegion432 X o t R hR ord d Z hZ w
  apply AtSupport.fromEval _ (Env.compact h.cont) h.depends
  intro U
  have hh:=h.support U
  rw [←YM.CF.Fixed.Tset_upperIndices,actualPortBufferedMatterRegion432] at hh
  exact hh
end
end Paper
#print axioms Paper.actualPortBufferedMatterRegion432
#print axioms Paper.actualPortBufferedInitialPhysicalMark432
