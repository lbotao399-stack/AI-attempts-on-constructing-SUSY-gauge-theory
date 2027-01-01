import ActualOldActualAffineLReadAgreement432

/-! Actual old copied Qbar total physical mean source agreement.
Even the proof-only zero completion is the same because identical
actual complete physical group mean implies same zero test.
Actual selected strict branch is still separately required for
the affine derivative source. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualPredictorTrueMean851
noncomputable section
open scoped BigOperators Matrix
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
variable (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
variable (U V:Config N.val)

theorem actualOldDirectConnectorGroupFieldReadEq432(d:ActualFirstVariableOffsetChoice L J)
    (h:∀e∈actualOldDirectReferenceDQReads432 N D,U e=V e):
    actualOldDirectReferenceConnectorGroup432 N U D d=
      actualOldDirectReferenceConnectorGroup432 N V D d:=by
  apply Subtype.ext
  apply Subtype.ext
  change fundamental (actualOldDirectReferenceConnectorGroup432 N U D d)=
    fundamental (actualOldDirectReferenceConnectorGroup432 N V D d)
  unfold actualOldDirectReferenceConnectorGroup432 actualFirstProtectedConnectorGroup432
  simp only [fund_mul,actualFirstProtectedRootFrameGroupMatrix432,actualFirstFramePathGroupMatrix432,
    actualFirstProtectedRootFrameInverseGroupMatrix432,actualFirstProtectedRootFrameMatrix432,
    actualFirstProtectedRootFrameInverse432]
  have hL:=actualOldFramePathFieldReads432 U V 0 D.rootL
    (actualOrderedLiftRoute D.σL (D.lift (D.member d))) (fun e he=>
    h e (Finset.mem_union_left _ (Finset.mem_union_left _
      (actualAllOrderPreliminaryLinkMem D.rootL D.lift (D.member d) D.σL e he))))
  have hR:=actualOldFramePathFieldReads432 U V 0
    (endSigned D.rootR (actualOrderedLiftRoute D.σR (D.lift (D.member d))))
    (reverseGaugeRoute (actualOrderedLiftRoute D.σR (D.lift (D.member d)))) (fun e he=>by
      rw [actualReverseRouteReadList] at he
      exact h e (Finset.mem_union_left _ (Finset.mem_union_right _
        (actualAllOrderPreliminaryLinkMem D.rootR D.lift (D.member d) D.σR e (by simpa using he)))))
  have hC:=actualOldFramePathFieldReads432 U V 0
    (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d))) (List.replicate L (.inl D.axis))
    (fun e he=>h e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨d,Finset.mem_univ _,List.mem_toFinset.mpr he⟩)))
  rw [hL,hR,hC]

variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V0 V1:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V0)
  (T':ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V1)

theorem actualOldCopiedQbarPhysicalReadEq432(b:Link M.val)
    (hD:T.bond actualFirstIdentityChannel432 b=T'.bond actualFirstIdentityChannel432 b)
    (h:∀e∈T.physicalDQReads actualFirstIdentityChannel432 b,
      actualOldOrdinaryCopiedField432 N step.L V0 e=actualOldOrdinaryCopiedField432 N step.L V1 e):
    actualOldCopiedPredictorTotal432 T b=actualOldCopiedPredictorTotal432 T' b:=by
  have hc:T.connector actualFirstIdentityChannel432 b=T'.connector actualFirstIdentityChannel432 b:=by
    funext d
    unfold ActualOldOrdinarySharedReferenceTable432.connector
    rw [←hD]
    apply actualOldDirectConnectorGroupFieldReadEq432
    intro e he
    apply actualOldCopiedSignedReadEq432 actualFirstIdentityChannel432 e
    exact h _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
  unfold actualOldCopiedPredictorTotal432
  rw [hc]

end
end Step17Source.Occupied.Marked
