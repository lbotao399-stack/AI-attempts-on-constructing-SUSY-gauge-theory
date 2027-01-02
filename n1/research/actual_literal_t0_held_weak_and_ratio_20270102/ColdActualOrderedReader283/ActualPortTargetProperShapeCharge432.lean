import ActualPortTargetProperShapeChargeCore432
import ActualPortTargetReferenceNonzero432
/-! True AP signed proper shape preserves the actual target
charge form and determinant-one Berezin orientation. One whole
unitary on all Spin×color×site fields; no per-word phase. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.CF.SU YM.Lattice Matrix
open scoped Matrix BigOperators Matrix.Norms.L2Operator Kronecker
noncomputable section
set_option maxHeartbeats 1000000
variable {N:Side}

theorem actualPortTargetShapeDetOne432 [LinearOrder (Tx N (Fin 3))]
    (a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)(d:Site N):
    (actualPortNativeShapeRealCut432 N a S d).val.det=1:=by
  let W:=(actualPortNativeShapeRealCut432 N a S d).val
  let C:Op (Tx N (Fin 3)):=spin N (Fin 3) actualPortTargetChargeLight432
  have hmap:ExteriorAlgebra.map W.toLin' (actualPortGrassGaussian432 C)=actualPortGrassGaussian432 C:=by
    have hc:W*C*Wᵀ=C:=actualPortTargetShapeCharge432 a S h d
    calc
      _=actualPortGrassGaussian432 (W*C*Wᵀ):=actualPortGrassMapGaussian432 W C
      _=actualPortGrassGaussian432 C:=congrArg actualPortGrassGaussian432 hc
  have hz:=actualPortBerezinMapApply432 W.toLin' (actualPortGrassGaussian432 C)
  rw [hmap,LinearMap.det_toLin'] at hz
  exact mul_right_cancel₀ (actualPortTargetReferenceNonzero432 N) (by simpa using hz.symm)
end
end Paper
#print axioms Paper.actualPortTargetShapeDetOne432
