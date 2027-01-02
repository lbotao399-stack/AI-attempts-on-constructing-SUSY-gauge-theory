import ActualOldNativeCanonicalOwnerComplexRatioAllLabelsIntegral432
import ActualOldNativeAlignedScheduledWickObserver432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualRepairCompatiblePair851
  OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (T:ActualOldNativeAffineChannel432→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable {Seed:Type}[Fintype Seed]
variable (sites0:Seed→Finset (NativeSite M.val))(tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)(r:ℝ)
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
variable (y:ℝ)(χ rho:ℝ→ℝ)(δ Wth cchart:ℝ)
variable {Klabel:Type}(selectedK:Finset Klabel)(Xsupport:Klabel→Finset (XuGap.ActualFiniteSU2OverlapU01.Site N.val))
variable (sg βc:ℂ)

variable {FineCell CoarseCell:Type}
variable (gf:XuGap.ActualFiniteSU2OverlapU01.Site N.val→SU2)
  (gc:XuGap.ActualFiniteSU2OverlapU01.Site M.val→SU2)
variable (CF:XuGap.ActualRepairReferenceCell851.CellComplex (n:=N.val) (Cell:=FineCell))
  (CC:XuGap.ActualRepairReferenceCell851.CellComplex (n:=M.val) (Cell:=CoarseCell))
variable (aF aC:ℝ)(RF RC:ℕ→ℝ)(rankF:FineCell→ℕ)(rankC:CoarseCell→ℕ)
variable (netF:FineCell→List (XuGap.ActualFiniteSU2OverlapU01.Site N.val→SU2))
  (netC:CoarseCell→List (XuGap.ActualFiniteSU2OverlapU01.Site M.val→SU2))
  (KF KC:ℕ)(d0:ℝ)(χrepair:ℝ→ℝ)

/-- Actual repair instruction from THIS physical stage, same L,V,tag
as the canonical active Haar owner/ratio integral, not an independent
repair record or replacement gauge law. -/
def actualOldNativeCanonicalAlignedW1Instruction432:
    ActualOldNativeAlignedScheduledRepair432 N.val M.val FineCell CoarseCell:=
  ⟨step.L,step.hL,hNM,V,gf,gc,CF,CC,aF,aC,RF,RC,rankF,rankC,netF,netC,KF,KC,tag,d0,χrepair⟩

variable [LinearOrder (SignedSlot (Slot M.val))]
/-- Exact existing actual B1 same-original-law all-label integral with
the literal corrected raw W1 observer on its own Uact and Uheld.
No second scalar or independent normalized law, no new partition
assumption. Every original integral hypothesis (including the
measurability and positive matrix/weighted floor/radius) is retained
by this exact partial application. -/
noncomputable abbrev actualOldNativeCanonicalOwnerAlignedW1Integral432
    (cutF:NativeSite N.val)(cutC:NativeSite M.val)(η K a0:ℝ)(wave:ℂ)(U0:Config N.val)
    (keep:ActualOldNativePrimitiveKeep432 ((actualOldNativeCanonicalAlignedW1Instruction432 step hNM V tag gf gc CF CC aF aC RF RC rankF rankC netF netC KF KC d0 χrepair).paths cutF cutC η K a0 wave U0))
    {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot N.val))(out:Finset (SignedSlot (Slot M.val)))
    (h:ℝ)(rare:Config N.val→Prop):=
  let R:=actualOldNativeCanonicalAlignedW1Instruction432 step hNM V tag gf gc CF CC aF aC RF RC rankF rankC netF netC KF KC d0 χrepair
  actualOldNativeCanonicalOwnerComplexRatioAllLabelsIntegral432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a β hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y χ rho δ Wth cchart selectedK Xsupport sg βc
    (R.observer cutF cutC η K a0 wave U0 keep key out h rare)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalAlignedW1Instruction432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalOwnerAlignedW1Integral432
