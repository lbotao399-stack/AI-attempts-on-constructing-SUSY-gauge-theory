import YM.CF.Scree.Locus
/-! Original reset scale on the entire actual Fock space as one
continuous linear map, retaining the exact same beam normalization. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scree YM.CF.Spire YM.CF.Tap YM.CF.Dial YM.CF.Fock YM.CF.Peaks YM.CF.SU YM.Lattice NormedSpace
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 500000
def actualPaperNativeOriginalScaleZCLM432(N:Side)(Q:Op SU.Slot):Phys N→L[ℂ]Phys N:=
  let Z:=exp (-(plankP N Q))
  (skyGlow (mateK N) Z (mateK N))⁻¹ • acts (quant Z)
theorem actualPaperNativeOriginalScaleZCLMApply432(N:Side)(Q:Op SU.Slot)(v:Phys N):
    actualPaperNativeOriginalScaleZCLM432 N Q v=scaleZ Q v:=rfl
end
end Paper
#print axioms Paper.actualPaperNativeOriginalScaleZCLMApply432
