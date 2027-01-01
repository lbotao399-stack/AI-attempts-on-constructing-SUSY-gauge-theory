import ActualPortNativeProperShape432
import ActualPortMarkedStrength432
/-! Exact actual physical field-strength read under a proper signed
shape or a translation: same native U, actual transformed matter
node and signed rotated square. No reflected backward square is
silently replaced by a forward plaquette. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.SU YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 500000
variable {N:Side}

theorem actualPortNativeShapeStrength432(a:Shape)(U:Bkg (More N))(x:Site N)(i j:Axis)(c:Fin 3):
    actualPortNativeStrengthPauli432 (stir inert a U) x i j c=
      Matrix.trace (actualPortTargetPauli432 c*fund
        (travel U (node (a.mills N x)) ((square i j).map (·.rotate a.s))))/(2*Complex.I):=by
  unfold actualPortNativeStrengthPauli432
  rw [Scroll.levity inert a U (node x) (square i j),←a.nodex]
  rfl

theorem actualPortTargetShapeStrength432(a:Shape)(U:Bkg (More N))(x:Site N)(i j:Axis)(c:Fin 3):
    actualPortTargetStrengthLight432 (actualPortNativeGaugeField432 (stir inert a U)) x i j c=
      Matrix.trace (actualPortTargetPauli432 c*fund
        (travel U (node (a.mills N x)) ((square i j).map (·.rotate a.s))))/(2*Complex.I):=by
  rw [actualPortMarkedStrengthGeometry432,actualPortNativeShapeStrength432]
end
end Paper
#print axioms Paper.actualPortNativeShapeStrength432
#print axioms Paper.actualPortTargetShapeStrength432
