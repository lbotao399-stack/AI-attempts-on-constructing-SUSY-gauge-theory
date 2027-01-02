import ActualFirstNativeXiLiteralW1ResolvedReadEq432
import ActualFirstNativeResolvedHeldAssignmentReadForAllKeep432
import ActualOldNativeXiLiteralW1Values432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedComponentIntegrated851 XuGap.ActualSignedWickAssignmentRead851
  OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
variable {n m:ℕ}[NeZero n][NeZero m]{Z:Type}
variable [LinearOrder (SignedSlot (Slot m))]
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (wave:ℂ)(raw:Z→Config n)(p0:ActualOldNativeHeldPair432 n m)(p:Z→ActualOldNativeHeldPair432 n m)
local notation "Read" => ActualOldCorrectedPhysicalRead432 n m
local notation "Bank" => fun t=>actualOldNativeXiLiteralW1Bank432 L hL hn t cutF cutC η K a wave
local notation "Shape" => fun r t=>actualOldNativeXiLiteralW1Shape432 L hL hn r t cutF cutC η K a wave
variable (x y:Z)
local notation "AgreeT" => fun t:Read=>actualFirstNativeCorrectedTokenValue432 (raw x) (p x) t=actualFirstNativeCorrectedTokenValue432 (raw y) (p y) t
variable {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))
def actualFirstNativeXiLiteralW1AssignmentReadEq432
    (slotRead:ActualSlots (Slot n)→List Read)(outRead:SignedSlot (Slot m)→List Read)(scale:ℝ):=
  let Wt:Z→ActualOldNativePhysicalWickPrimitiveBank432 n m Read:=fun z=>Bank (p z)
  let sh:∀z,ActualOldNativePrimitiveShape432 (Bank p0) (Wt z):=fun z=>Shape p0 (p z)
  let hr:=actualFirstNativeXiLiteralW1ResolvedReadEq432 L hL hn cutF cutC η K a wave raw p0 p x y
  actualFirstNativeResolvedHeldAssignmentReadForAllKeep432 (Bank p0) Wt sh x y AgreeT hr key slotRead outRead scale
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeXiLiteralW1AssignmentReadEq432
