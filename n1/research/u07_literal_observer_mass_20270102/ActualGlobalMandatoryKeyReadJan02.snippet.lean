/- Insert following corresponding optional read inclusions in ActualExplicitGlobalBranchRegistryJan02. Same original .inl owner packet, no changed graph/source. Source-only. -/
/-- Complete actual global branch preserves all selected mandatory owner
explicit coordinates through its prior/current packet union. -/
theorem actualExplicitCompleteGlobalMandatoryZJan02
    (I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs))
    (k:Key)(q:Owner)
    (hk:k.val=.inl q)
    (h:(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).table.admissible):
    (mandatoryPacket q).z⊆(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).keyZ k:=by
  classical
  unfold actualExplicitCompleteGlobalBranchJan02 at h ⊢
  split at h ⊢
  · change (mandatoryPacket q).z⊆(CPacket k).z
    unfold actualExplicitGlobalCurrentPacketJan02
    rw [hk]
    exact Finset.subset_union_right
  · exact False.elim h

theorem actualExplicitCompleteGlobalMandatoryRawJan02
    (I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))(j:Fin Lw.count)
    (A C:Bs)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List(Bs×Bs))
    (k:Key)(q:Owner)
    (hk:k.val=.inl q)
    (h:(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).table.admissible):
    (mandatoryPacket q).raw⊆(actualExplicitCompleteGlobalBranchJan02 D SLog mult sites r Kset O L cutN read0 keys
      W0 z0 regions regionKey mandatoryPacket optionalPacket priorPacket priorSupport w
      rD rS globalReads globalRaw globalCoarse priorRead comparisonRead RF RC forest xiF xiC cF cC
      admitted I0 cs j A C d bs).keyRaw k:=by
  classical
  unfold actualExplicitCompleteGlobalBranchJan02 at h ⊢
  split at h ⊢
  · intro e he
    have h0:e∈(CPacket k).raw:=by
      unfold actualExplicitGlobalCurrentPacketJan02
      rw [hk]
      exact Finset.mem_union_right _ he
    change e∈actualOldRHSCompleteFineRawRead432 RF forest _ (globalRaw k∪(CPacket k).raw)
    -- Literal original raw closure retains the supplied guard raw
    -- set as well as all raw/column/incoming/repair path reads.
    simp [actualOldRHSCompleteFineRawRead432,ActualOldPhysicalRead432.fullRawSet,
      actualOldCompleteRawReadUnion432,h0]
  · exact False.elim h

