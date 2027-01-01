import ActualOldCopiedFrameFieldReadAgreement432

/-! Exact original old copied predictor/dQ numerical field read
agreement at the same protected record. Complete rooted branch
uniqueness identifies its roots when comparing actual charts
(separate previous lemma), not assumed arbitrary fitted DQ.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
open scoped BigOperators Matrix
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
variable (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
variable (U V:Config N.val)

theorem actualOldCopiedConnectorMeanFieldReadEq432(a:ActualFrameInput N.val)(zL zR:FrameVec I)
    (h:∀e∈actualOldDirectReferenceDQReads432 N D,U e=V e):
    actualFirstProtectedConnectorMean432 U D.rootL D.rootR D.lift D.σL D.σR a zL zR D.r0 L J D.axis D.member=
    actualFirstProtectedConnectorMean432 V D.rootL D.rootR D.lift D.σL D.σR a zL zR D.r0 L J D.axis D.member:=by
  classical
  unfold actualFirstProtectedConnectorMean432
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  unfold actualFirstProtectedRootFrameMatrix432 actualFirstProtectedRootFrameInverse432
  have hL:=actualOldFramePathFieldReads432 U V a D.rootL (actualOrderedLiftRoute D.σL (D.lift (D.member d)))
    (fun e he=>h e (Finset.mem_union_left _ (Finset.mem_union_left _
      (actualAllOrderPreliminaryLinkMem D.rootL D.lift (D.member d) D.σL e he))))
  have hR:=actualOldFramePathFieldReads432 U V a
    (endSigned D.rootR (actualOrderedLiftRoute D.σR (D.lift (D.member d))))
    (reverseGaugeRoute (actualOrderedLiftRoute D.σR (D.lift (D.member d)))) (fun e he=>by
      rw [actualReverseRouteReadList] at he
      exact h e (Finset.mem_union_left _ (Finset.mem_union_right _
        (actualAllOrderPreliminaryLinkMem D.rootR D.lift (D.member d) D.σR e (by simpa using he)))))
  have hC:=actualOldFramePathFieldReads432 U V a
    (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d))) (List.replicate L (.inl D.axis))
    (fun e he=>h e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨d,Finset.mem_univ _,List.mem_toFinset.mpr he⟩)))
  rw [hL,hR,hC]

theorem actualOldDirectReferencePredictorFieldReadEq432
    (h:∀e∈actualOldDirectReferenceDQReads432 N D,U e=V e):
    actualOldDirectReferencePredictorMatrix432 N U D=actualOldDirectReferencePredictorMatrix432 N V D:=by
  unfold actualOldDirectReferencePredictorMatrix432
  rw [actualOldCopiedConnectorMeanFieldReadEq432 N D U V 0 D.zL D.zR h]

theorem actualOldDirectReferencePredictorGermFieldReadEq432(q:ActualOldDirectCol432 N)
    (h:∀e∈actualOldDirectReferenceDQReads432 N D,U e=V e):
    actualOldDirectReferencePredictorGerm432 N U D q=actualOldDirectReferencePredictorGerm432 N V D q:=by
  funext t
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  let b:=actualOldDirectFrameInput432 N q
  have hL:=actualOldReferenceFrameVelocityFieldReads432 N U V WL D.zL b (fun e he=>
    h e (Finset.mem_union_left _ (Finset.mem_union_left _
      (actualFirstChosenFrameReads_subset432 D.rootL D.lift D.σL he))))
  have hR:=actualOldReferenceFrameVelocityFieldReads432 N U V WR D.zR b (fun e he=>
    h e (Finset.mem_union_left _ (Finset.mem_union_right _
      (actualFirstChosenFrameReads_subset432 D.rootR D.lift D.σR he))))
  unfold actualOldDirectReferencePredictorGerm432
  dsimp
  rw [hL,hR]
  exact congrArg actualFirstProtectedNormalizedMean432
    (actualOldCopiedConnectorMeanFieldReadEq432 N D U V _ _ _ h)

theorem actualOldDirectReferenceDQFieldReadEq432(c:Fin 3)(q:ActualOldDirectCol432 N)
    (h:∀e∈actualOldDirectReferenceDQReads432 N D,U e=V e):
    actualOldDirectReferenceDQValue432 N U D c q=actualOldDirectReferenceDQValue432 N V D c q:=by
  unfold actualOldDirectReferenceDQValue432
  rw [actualOldDirectReferencePredictorGermFieldReadEq432 N D U V q h,
    actualOldDirectReferencePredictorFieldReadEq432 N D U V h]
end
end Step17Source.Occupied.Marked
