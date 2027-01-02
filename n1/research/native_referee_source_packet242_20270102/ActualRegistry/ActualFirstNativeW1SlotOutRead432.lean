import ActualFirstNativeThreeGridTokenValue432
import ActualOldNativeXiLiteralW1Values432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
  OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
def actualFirstNativeW1SlotSite432:ActualSlots (Slot n)→Site n
  | .inl v=>v.1
  | .inr (.inl (.inl v))=>v.1
  | .inr (.inl (.inr v))=>v.1
  | .inr (.inr (.inl v))=>v.1
  | .inr (.inr (.inr v))=>v.1
def actualFirstNativeW1OutSite432:SignedSlot (Slot m)→Site m
  | .inl v=>v.1
  | .inr v=>v.1
def actualFirstNativeW1SlotRead432(k:ActualSlots (Slot n)):List (ActualOldCorrectedPhysicalRead432 n m):=
  [.inl (.fineSite (actualFirstNativeW1SlotSite432 k))]
def actualFirstNativeW1OutRead432(k:SignedSlot (Slot m)):List (ActualOldCorrectedPhysicalRead432 n m):=
  [.inl (.coarseSite (actualFirstNativeW1OutSite432 k))]
theorem actualFirstNativeW1SlotReadValue432(U:Config n)(p:ActualOldNativeHeldPair432 n m)(k:ActualSlots (Slot n)):
    ∀r∈actualFirstNativeW1SlotRead432 (m:=m) k,actualFirstNativeCorrectedTokenValue432 U p r=1:=by
  intro r hr
  have h:r=.inl (.fineSite (actualFirstNativeW1SlotSite432 k)):=List.mem_singleton.mp hr
  subst r
  rfl
theorem actualFirstNativeW1OutReadValue432(U:Config n)(p:ActualOldNativeHeldPair432 n m)(k:SignedSlot (Slot m)):
    ∀r∈actualFirstNativeW1OutRead432 (n:=n) k,actualFirstNativeCorrectedTokenValue432 U p r=1:=by
  intro r hr
  have h:r=.inl (.coarseSite (actualFirstNativeW1OutSite432 k)):=List.mem_singleton.mp hr
  subst r
  rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeW1SlotReadValue432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeW1OutReadValue432
