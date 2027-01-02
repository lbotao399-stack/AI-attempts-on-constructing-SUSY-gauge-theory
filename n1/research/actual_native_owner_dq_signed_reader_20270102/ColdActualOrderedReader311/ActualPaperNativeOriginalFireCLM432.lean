import YM.CF.Dial.Beet
/-! Literal original fire operator as continuous linear map on its
entire input ket, with exactly the original sect0 and chargeA
normalizer, pailL and quant(ticketT). No supplied norm bound. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Fock YM.CF.Peaks YM.CF.Tulip YM.CF.Rush YM.CF.Drapes YM.Lattice
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 500000
variable {N F:Side}
def actualPaperNativeOriginalFireCLM432(S:Script YM.CF.Tulip.Male)(G:Ratio N F)(i:YM.CF.Tulip.Male)(x:Coil N F):
    Wave (Iota G)→L[ℂ] Wave (Single N):=
  ((sect0 G*chargeA S G i x)⁻¹:ℂ) •
      ((pailL (patchQ G) (reefS G true)).comp (acts (quant (ticketT S true i G x))))
theorem actualPaperNativeOriginalFireCLMApply432(S:Script YM.CF.Tulip.Male)(G:Ratio N F)(i:YM.CF.Tulip.Male)(x:Coil N F)(v:Wave (Iota G)):
    actualPaperNativeOriginalFireCLM432 S G i x v=fire S G i x v:=rfl
end
end Paper
#print axioms Paper.actualPaperNativeOriginalFireCLMApply432
