import ActualPortFixedPositiveList432
/-! Actual physical finite positive-test word family and reflected
pair locality in the genuine original Fixed net. Finite linear
combinations remain in the original positive algebra; reflected pair
test support is the actual reflected read roster union direct read
roster, not an assumed entire half-space. No positivity of the
interacting normalization or fitted transfer asserted. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1000000
variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortFixedPhysicalPositiveList432(X:Sheen m B)(o:Site (CSide m B))(t:E)(R:ℝ)(hR:0≤R)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)(i:Axis)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (l:List (ℂ×List (Site (CSide m B)×ActualPortFieldLight432)))
    (hpos:∀w∈l,∀a∈w.2,0<((node a.1) i).val∧((node a.1) i).val+2<(CSide m B).val)
    (heven:∀w∈l,actualPortPhysicalWordParity432 w.2=false):
    YM.CF.Fixed.PositiveTest i (actualPortFixedTestLinComb432 (l.map fun w=>
      (w.1,actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w.2))):=by
  apply actualPortFixedPositiveList432
  intro z hz
  obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hz
  exact actualPortEmuDressedOriginalPositive432 X o t R hR ord d Z hZ w.2 i (hpos w hw) (heven w hw)

theorem actualPortFixedPhysicalReflectedPairInRegion432(X:Sheen m B)(o:Site (CSide m B))(t:E)(R:ℝ)(hR:0≤R)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)(i:Axis)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432)):
    YM.CF.Fixed.InRegion (YM.CF.Fixed.reflRegion (CSide m B) i (actualPortPhysicalWordReadFinset432 w) ∪
        actualPortPhysicalWordReadFinset432 v)
      (Bool.xor (actualPortPhysicalWordParity432 w) (actualPortPhysicalWordParity432 v))
      (YM.CF.Fixed.reflectTest i (actualPortPhysicalWordParity432 w) (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w)*
        actualPortEmuDressedEvaluatedTest432 X o t R ord d Z v):=by
  have hw:=actualPortEmuDressedOriginalInRegion432 X o t R hR ord d Z hZ w
  have hv:=actualPortEmuDressedOriginalInRegion432 X o t R hR ord d Z hZ v
  exact ((hw.rotate i).enlarge _ subset_union_left).mul (hv.enlarge _ subset_union_right)
end
end Paper
#print axioms Paper.actualPortFixedPhysicalPositiveList432
#print axioms Paper.actualPortFixedPhysicalReflectedPairInRegion432
