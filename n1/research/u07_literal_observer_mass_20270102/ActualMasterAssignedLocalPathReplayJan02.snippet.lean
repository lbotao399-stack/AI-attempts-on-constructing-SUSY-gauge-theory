/- Insert in direct master after TraceOpenPathLocal/TracePairPathLocal.
Requires ActualAssignedPathVectorReplayJan02 and the new exact
canonical local absolute label membership lemma. Actual assignment
d is the existing uniquely restricted source, not a new choice. -/
theorem actualExplicitMasterTraceLocalAssignmentAbsJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ):
    let p:=actualExplicitMasterLocalRepresentativeJan02 anchor σ ls
    let hp:=actualExplicitMasterLocalRepresentativeMemJan02 anchor σ ls
    let d:=actualExplicitMasterActualLocalAssignmentJan02 anchor σ p hp
    let ky:=actualOldLaterInheritedThreeListKey432
      (actualExplicitMasterLocalIncomingBasisJan02 anchor σ p)
      (actualExplicitMasterLocalComparisonBasisJan02 anchor σ p)
    ∀i,∃ k∈σ.members,
      actualExplicitAbsoluteSlotLabelJan02 ky
        (actualOldResolvedOpen432 N M WMaster).bank
        (actualOldResolvedPair432 N M WMaster).bank d i∈
      (actualExplicitGlobalOwnerTraceJan02 p k).assignment:=by
  classical
  dsimp only
  let p:=actualExplicitMasterLocalRepresentativeJan02 anchor σ ls
  have hp:=actualExplicitMasterLocalRepresentativeMemJan02 anchor σ ls
  intro i
  let d:=actualExplicitMasterActualLocalAssignmentJan02 anchor σ p hp
  let ky:=actualOldLaterInheritedThreeListKey432
      (actualExplicitMasterLocalIncomingBasisJan02 anchor σ p)
      (actualExplicitMasterLocalComparisonBasisJan02 anchor σ p)
  let v:=actualExplicitAbsoluteSlotLabelJan02 ky
    (actualOldResolvedOpen432 N M WMaster).bank (actualOldResolvedPair432 N M WMaster).bank d i
  have hv:v∈actualExplicitMasterLocalAbsPathLabelsJan02 anchor σ p:=by
    unfold v d actualExplicitMasterActualLocalAssignmentJan02
    exact actualExplicitCanonicalLocalAbsoluteMemJan02 WMaster (ga p) (gc p) (gd p)
      (actualExplicitMasterLocalAbsPathLabelsJan02 anchor σ p)
      (actualExplicitMasterLocalAbsRestrictJan02 anchor σ p hp)
      (actualExplicitMasterLocalAbsNoRawJan02 anchor σ p hp)
      (actualExplicitMasterGlobalSendClosureJan02 anchor σ p hp) i
  obtain ⟨j,k,hk,ho,hj⟩:=(actualExplicitMasterLocalAbsMemJan02 anchor σ p hp v).mp hv
  refine ⟨k,hk,?_⟩
  rw [actualExplicitMasterTraceAssignmentsExactJan02 p (Finset.mem_filter.mp hp).2.1 k]
  exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange.mpr j.isLt,ho⟩,hj⟩

/-- Complete actual selected O/C coefficient replay, no assertion
about unchosen path values. The remaining triangle equations are
the purely structural transport compatibility for the original
nine primitive banks and their composed O/C label maps. -/
theorem actualExplicitMasterTraceAssignedPathVectorLocalJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (z z':(Aσ anchor σ).used→ℝ)
    (h:∀i:actualExplicitMasterTraceNestedUsedJan02 anchor σ ls,z i.val=z' i.val)
    (hNames:Function.Injective regionNames):
    let p:=actualExplicitMasterLocalRepresentativeJan02 anchor σ ls
    let hp:=actualExplicitMasterLocalRepresentativeMemJan02 anchor σ ls
    let d:=actualExplicitMasterActualLocalAssignmentJan02 anchor σ p hp
    let ky:=actualOldLaterInheritedThreeListKey432
      (actualExplicitMasterLocalIncomingBasisJan02 anchor σ p)
      (actualExplicitMasterLocalComparisonBasisJan02 anchor σ p)
    actualPathAssignmentVector ky
      (actualOldResolvedOpen432 N M (actualExplicitMasterClassWickJan02 anchor σ z)).bank
      (actualOldResolvedPair432 N M (actualExplicitMasterClassWickJan02 anchor σ z)).bank 1
      (actualPhysicalAssignmentTransport432 ky (actualExplicitMasterClassWickShapeJan02 anchor σ z).physicalOpen
        (actualExplicitMasterClassWickShapeJan02 anchor σ z).physicalPair d)=
    actualPathAssignmentVector ky
      (actualOldResolvedOpen432 N M (actualExplicitMasterClassWickJan02 anchor σ z')).bank
      (actualOldResolvedPair432 N M (actualExplicitMasterClassWickJan02 anchor σ z')).bank 1
      (actualPhysicalAssignmentTransport432 ky (actualExplicitMasterClassWickShapeJan02 anchor σ z').physicalOpen
        (actualExplicitMasterClassWickShapeJan02 anchor σ z').physicalPair d):=by
  dsimp only
  let p:=actualExplicitMasterLocalRepresentativeJan02 anchor σ ls
  let hp:=actualExplicitMasterLocalRepresentativeMemJan02 anchor σ ls
  let d:=actualExplicitMasterActualLocalAssignmentJan02 anchor σ p hp
  let ky:=actualOldLaterInheritedThreeListKey432
      (actualExplicitMasterLocalIncomingBasisJan02 anchor σ p)
      (actualExplicitMasterLocalComparisonBasisJan02 anchor σ p)
  apply actualSelectedTransportedPathVectorReplayJan02
  · intro i q hd
    obtain ⟨k,hk,hv⟩:=actualExplicitMasterTraceLocalAssignmentAbsJan02 anchor σ ls i
    have hLabel:(⟨ky i,.inl ⟨q.1,q.2⟩⟩:ActualExplicitAbsoluteSlotLabelJan02
      (actualOldResolvedOpen432 N M WMaster).bank (actualOldResolvedPair432 N M WMaster).bank)∈
      (actualExplicitGlobalOwnerTraceJan02 p k).assignment:=by
      simpa [actualExplicitAbsoluteSlotLabelJan02,hd] using hv
    exact actualExplicitMasterTraceOpenPathLocalJan02 anchor σ ls z z' h k hk
      (ky i) q.1 q.2 hNames hLabel
  · intro i j q hd
    obtain ⟨k,hk,hv⟩:=actualExplicitMasterTraceLocalAssignmentAbsJan02 anchor σ ls i
    have hLabel:(⟨ky i,.inr (.inl ⟨ky j,q⟩)⟩:ActualExplicitAbsoluteSlotLabelJan02
      (actualOldResolvedOpen432 N M WMaster).bank (actualOldResolvedPair432 N M WMaster).bank)∈
      (actualExplicitGlobalOwnerTraceJan02 p k).assignment:=by
      simpa [actualExplicitAbsoluteSlotLabelJan02,hd] using hv
    exact actualExplicitMasterTracePairPathLocalJan02 anchor σ ls z z' h k hk
      (ky i) (ky j) q hNames hLabel
