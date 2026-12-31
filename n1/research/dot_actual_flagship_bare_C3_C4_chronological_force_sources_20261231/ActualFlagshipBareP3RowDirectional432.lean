import ActualFlagshipBareJointNoiseSecond432
import ActualFlagshipBarePriorC3Gauge432

/-! Actual positive row's physical quadratic coefficient. The
noise sign matches the existing actual P2 positive row minus
coarse load. No second signed-channel averaging of the noise. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFlagshipBareP3RowSecond432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (v:ActualJointTangent432 N M→ℝ)(B:FirstStationaryPotential M):
    ActualJointPositiveRow432 N M→ℝ:=
  let A:FirstStationaryPotential N:=fun e=>v (.inl e)
  let χ:ActualJointCoarseFrame432 M→ℝ:=fun e=>v (.inr e)
  fun r=>match r with
  | .inl (h,.inl p)=>
    let center:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
    let Ah:=actualOrdinarySignedPotential center h A
    actualOrdinaryStationaryChannelScale*Real.sqrt row.cdfine*
      actualOrdinaryStationaryF2 Ah p
  | .inl (h,.inr p)=>
    let center:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
    let Ah:=actualOrdinarySignedPotential center h A
    actualOrdinaryStationaryChannelScale*
      (actualFlagshipBareEll0432 gaugeHs row (actualOrdinaryStationaryF2 Ah) p+
        actualFlagshipBareEll1432 gaugeHs row Ah (actualOrdinaryStationaryF1 Ah) p)
  | .inr b=>-Real.sqrt step.κ*
    actualFlagshipJointNoise2Explicit432 step data cutF read A χ B b

/-- Literal row polynomial differential, not numerical Cauchy
estimate or an independently assigned force. Native proof of
equality with the complete actual group's iterated derivative
must use the same physical two-jet coefficient theorem. -/
def actualFlagshipBareP3RowDirectional432 {Key:Type}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (record:Key→ActualOrdinaryClassicalC3Record N)
    (v w:ActualJointTangent432 N M→ℝ)(B:FirstStationaryPotential M):ℝ:=
  let E1:=actualFlagshipBareJointPositiveRow432 gaugeHs step row data cutF read
  let E2:=actualFlagshipBareP3RowSecond432 gaugeHs step row data cutF read
  (∑ r:ActualJointPositiveRow432 N M,
    E1 w r*E2 v B r+
      (E1 v r-actualFlagshipBarePhysicalNoiseLoad432 step B r)*
        (E2 (v+w) B r-E2 v B r-E2 w 0 r))+
    actualOrdinaryClassicalC3ForceComplete record
      (fun e=>v (.inl e)) (fun e=>w (.inl e))

end Step17Source.Occupied.Marked
