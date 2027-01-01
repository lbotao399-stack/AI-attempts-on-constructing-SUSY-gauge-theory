import Step05ActualFullPathMatchingNearSlotReserve432
import Step05ActualNearStruckSlotProduct432

/-! Actual matching auxiliary cancellation, separate base near
and true derivative-struck slot majorants. Never raise a fixed
Gaussian derivative polynomial to the whole near-slot count. -/
noncomputable section
namespace XuGap.MagneticGrid
open scoped BigOperators
open Finset

theorem actualFullPathMatchingNearStruckSlot432 {S K:Type}
    [Fintype S][DecidableEq S][LT K]{T:S→Type*}[∀s,Fintype (T s)]
    (key:S↪K)(dec:∀s,T s→ActualChoice851 K)
    (w:∀s,T s→ℝ)(u B:ℝ)(hu:0<u)(hB:1≤B)
    (near struck:Finset S)(D:S→ℝ)(hD:∀s,0≤D s)
    (hw:∀s t,0≤w s t)
    (hrow:∀s,∑t,w s t*actualPathAux851 u (dec s t)≤
      if s∈struck then D s else if s∈near then B else 1):
    (∑d:∀s,T s,actualValidPathBareWeight851 key dec w d)≤
      B^near.card*(∏s∈struck,D s):=
  (actualFullPathMatchingSlotCap432 key dec w u hu _ hw hrow).trans
    (actualNearStruckSlotProduct432 near struck B D hB hD)

end XuGap.MagneticGrid
#print axioms XuGap.MagneticGrid.actualFullPathMatchingNearStruckSlot432
