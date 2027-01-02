import ActualOldReverseCompleteRawRecordConstructor432
import ActualOldNativeCenteredForest432
import ActualExplicitClassicalGaugeCarrierJan02

/-! Direct actual outer sample projection. The historical
B7ActualOldOuterSampleChartRebind import is absent from tracked
source; this fresh physical source uses the literal tracked
whole raw record type and exact original native centered forest.
No new tags, Haar coordinates or weights. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap.ActualFiniteSU2OverlapU01
open Step17Source.Occupied.HardTwo
variable {N M:ℕ+} {TagA TagB Pad:Type}
 [Fintype TagA] [Nonempty TagA] [Fintype TagB] [Nonempty TagB]
 [Fintype Pad] [Fintype FrameOrder]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (sample:ActualOldReverseWholeRawSample432 M.val TagA TagB FrameOrder (Link N.val) Pad)

def actualExplicitOuterSampleSiteTagJan02:Site M.val→TagA:=sample.1.1
def actualExplicitOuterSampleBondTagJan02:Link M.val→TagB:=sample.1.2.1
def actualExplicitOuterSampleFrameOrderJan02:Site M.val→FrameOrder:=sample.1.2.2
def actualExplicitOuterSampleFrozenFieldJan02:Config N.val:=sample.2∘Sum.inl

def actualExplicitOuterSampleForestJan02
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val):ActualAuxiliaryForestPaths N.val:=
  actualOldNativeAuxiliaryForest432 step.L step.hL hNM
    (actualExplicitOuterSampleFrameOrderJan02 sample)

end Step17Source.Occupied.Marked
