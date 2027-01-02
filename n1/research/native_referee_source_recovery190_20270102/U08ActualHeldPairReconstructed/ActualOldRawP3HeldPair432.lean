import ActualOldRawP3HeldSpin432
import ActualOldNativeFixedThreeListWick432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedComponentIntegrated851 OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948 Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
variable (R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)
variable (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)(U0:Config n)
variable (keep:ActualOldNativePrimitiveKeep432 (R.paths cutF cutC η K a wave U0))
local notation "B"=>R.resolved cutF cutC η K a wave U0 keep

set_option quotPrecheck false
local notation "CP"=>actualOldNativeFixedPairPath432 (B).plus (B).J (B).Pc (B).minus (B).P (B).M0 (B).Mc

theorem rawP3ActualHeldPairCoeffZero432(U:Config n)(i j:Slot n)
 (h:(i.2.1.val<2∧j.2.1.val<2)∨(2 ≤ i.2.1.val∧2 ≤ j.2.1.val))
 (p:((CP).at U).Path (.inl i) (.inl j)):((CP).at U).coef (.inl i) (.inl j) p=0:=by
 change (OriginalActualThreeListOpenPairPaths851.actualContinuedPairPath ((B).plus.at U) ((B).J.at U) ((B).Pc.at U) ((B).minus.at U) ((B).P.at U) ((B).M0.at U) ((B).Mc.at U)).coef (.inl i) (.inl j)
   (cast (actualOldNativeFixedPairPathShape432 (B).plus (B).J (B).Pc (B).minus (B).P (B).M0 (B).Mc U (.inl i) (.inl j)) p)=0
 apply rawP3OrderedPairCoeffZero432
 rcases h with h|h
 · left; intro u; exact ⟨fun p=>rawP3ActualHeldMinusCoeffZero432 R cutF cutC η K a wave U0 keep U i u h.1 p,fun p=>rawP3ActualHeldMinusCoeffZero432 R cutF cutC η K a wave U0 keep U j u h.2 p⟩
 · right; intro u; exact ⟨fun p=>rawP3ActualHeldPlusCoeffZero432 R cutF cutC η K a wave U0 keep U i u h.1 p,fun p=>rawP3ActualHeldPlusCoeffZero432 R cutF cutC η K a wave U0 keep U j u h.2 p⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawP3ActualHeldPairCoeffZero432
