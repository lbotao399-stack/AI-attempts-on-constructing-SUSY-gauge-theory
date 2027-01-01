import ActualPortNativeWilsonHeatTraceZero432
import ActualPortTargetProperShapeHeat432
/-! Literal target doubled raw heat Hermitian matrix trace zero on
the same actual frame and seam. This is exactly the source heat
vacuum scalar's unweighted exp(s Tr H/2)=1. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 300000
variable {N:Side}
theorem actualPortTargetHeatTraceZero432(d:Site N)(V:TargetNativeGaugeField (N*2)):
    trace (actualPortTargetFineH432 d V)=0:=
  actualPortNativeWilsonHeatTraceZero432
    (frame actualPortTargetMatrixAdjointHom432 (actualPortTargetFineLink432 V) d)
end
end Paper
#print axioms Paper.actualPortTargetHeatTraceZero432
