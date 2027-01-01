import ActualOldOrdinaryPerOwnerDecoratedGraphReads432

/-! Original physical per-owner decoration uses the six
literal colour-free token roles. An actual whole-site lift
has the same geometry if these filtered sets agree, regardless
of ordered numerical path lists. Explicit affine Z is a separate
original Used/graph-window registry, not a seventh callback here. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualRepairReferenceCell851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualOrdinaryProjectedComponentWindow851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {FineCell CoarseCell:Type}
variable (F:ActualAuxiliaryForestPaths n)
variable (CF:CellComplex (n:=n)(Cell:=FineCell))
variable (CC:CellComplex (n:=m)(Cell:=CoarseCell))
variable (B:ActualOrdinaryDecoratedRead n m)
variable (r s:List (ActualOldPhysicalRead432 n m))
variable (L:ℕ)(guardRaw:Finset (Link n))(guardCoarse:Finset (Link m))

structure ActualOldPhysicalTokenSetAgreement432:Prop where
  raw:ActualOldPhysicalRead432.rawSet r=ActualOldPhysicalRead432.rawSet s
  column:ActualOldPhysicalRead432.columnSet r=ActualOldPhysicalRead432.columnSet s
  incoming:ActualOldPhysicalRead432.incomingSet r=ActualOldPhysicalRead432.incomingSet s
  coarse:ActualOldPhysicalRead432.coarseSet r=ActualOldPhysicalRead432.coarseSet s
  fineSite:ActualOldPhysicalRead432.fineSiteSet r=ActualOldPhysicalRead432.fineSiteSet s
  coarseSite:ActualOldPhysicalRead432.coarseSiteSet r=ActualOldPhysicalRead432.coarseSiteSet s

/-- The actual complete ordered path lists may have different
enumeration order or repeated occurrences. Physical token-set
agreement is precisely enough for this support interface. -/
theorem actualOldPhysicalTokenSetOfMembership432
    (h:∀v:ActualOldPhysicalRead432 n m,v∈r↔v∈s):
    ActualOldPhysicalTokenSetAgreement432 r s:=by
  constructor <;> ext v <;>
    simp only [ActualOldPhysicalRead432.rawSet,ActualOldPhysicalRead432.columnSet,
      ActualOldPhysicalRead432.incomingSet,ActualOldPhysicalRead432.coarseSet,
      ActualOldPhysicalRead432.fineSiteSet,ActualOldPhysicalRead432.coarseSiteSet,
      List.mem_toFinset,List.mem_filterMap] <;>
    constructor <;>
    rintro ⟨x,hx,hf⟩ <;>
    exact ⟨x,(by first | exact (h x).mp hx | exact (h x).mpr hx),hf⟩

theorem actualOldFullPhysicalTokenRawCongr432
    (h:ActualOldPhysicalTokenSetAgreement432 r s):
    ActualOldPhysicalRead432.fullRawSet r F CF guardRaw=
      ActualOldPhysicalRead432.fullRawSet s F CF guardRaw:=by
  unfold ActualOldPhysicalRead432.fullRawSet
  rw [h.raw,h.column,h.incoming]

theorem actualOldFullPhysicalTokenCoarseCongr432
    (h:ActualOldPhysicalTokenSetAgreement432 r s):
    ActualOldPhysicalRead432.fullCoarseSet r L CC guardCoarse=
      ActualOldPhysicalRead432.fullCoarseSet s L CC guardCoarse:=by
  unfold ActualOldPhysicalRead432.fullCoarseSet
  rw [h.coarse,h.column]

theorem actualOldCompleteDecoratedPhysicalTokenCongr432
    (h:ActualOldPhysicalTokenSetAgreement432 r s):
    actualOldOrdinaryDecorateOwnerRead432 B r
      (ActualOldPhysicalRead432.fullRawSet r F CF guardRaw)
      (ActualOldPhysicalRead432.fullCoarseSet r L CC guardCoarse)=
    actualOldOrdinaryDecorateOwnerRead432 B s
      (ActualOldPhysicalRead432.fullRawSet s F CF guardRaw)
      (ActualOldPhysicalRead432.fullCoarseSet s L CC guardCoarse):=by
  unfold actualOldOrdinaryDecorateOwnerRead432
  rw [actualOldFullPhysicalTokenRawCongr432 F CF r s guardRaw h,
      actualOldFullPhysicalTokenCoarseCongr432 CC r s L guardCoarse h,h.fineSite,h.coarseSite]

theorem actualOldCompleteProjectedPhysicalTokenCongr432
    (h:ActualOldPhysicalTokenSetAgreement432 r s):
    ordinaryOutputCompleteSupport L
      (actualOldOrdinaryDecorateOwnerRead432 B r
      (ActualOldPhysicalRead432.fullRawSet r F CF guardRaw)
      (ActualOldPhysicalRead432.fullCoarseSet r L CC guardCoarse))=
    ordinaryOutputCompleteSupport L
      (actualOldOrdinaryDecorateOwnerRead432 B s
      (ActualOldPhysicalRead432.fullRawSet s F CF guardRaw)
      (ActualOldPhysicalRead432.fullCoarseSet s L CC guardCoarse)):=by
  rw [actualOldCompleteDecoratedPhysicalTokenCongr432 F CF CC B r s L guardRaw guardCoarse h]

end
end Step17Source.Occupied.Marked
