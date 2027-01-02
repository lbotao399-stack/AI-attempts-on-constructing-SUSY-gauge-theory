/- Insert in ActualExplicitTwoPhaseDirectProvenanceJan02 after
actualExplicitMasterTraceExplicitLocalJan02, with existing
MasterMandatory/global trace notations. Requires additional two
mandatory packet inclusion snippets. Source-only. -/
local notation "MasterMandCore"=>actualExplicitMasterMandatoryQueryCoreJan02
  (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
  (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
  (anchorsTag:=anchorsTag)(covered:=covered)(pot:=pot)

theorem actualExplicitMasterTraceOwnerKeyJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (o:Owner)(ho:o∈actualExplicitMasterLocalOwnersJan02 anchor σ ls):
    ∃ k∈σ.members,k.val=.inl o:=by
  have hb:o∈Bset:=actualOldGammaFullOwners_subset432 sites r mult Kset O
    C.gaugeStep.L C.cutF
    (GlobalTable (actualExplicitMasterLocalRepresentativeJan02 anchor σ ls)).table.decorated
    (actualExplicitMasterReboundComponentJan02 anchor σ ls) ho
  let p:Bset:=⟨o,hb⟩
  let k:=actualOldGlobalFullOwnerGasKey432 sites r mult Kset O p
  have hk:k∈(actualExplicitMasterReboundComponentJan02 anchor σ ls).val:=
    (actualOldGammaFullOwnerMem432 sites r mult Kset O C.gaugeStep.L C.cutF
      (GlobalTable (actualExplicitMasterLocalRepresentativeJan02 anchor σ ls)).table.decorated
      (actualExplicitMasterReboundComponentJan02 anchor σ ls) p).mp ho
  rw [actualExplicitMasterReboundMembersJan02 anchor σ ls] at hk
  exact ⟨k,hk,rfl⟩

theorem actualExplicitMasterTraceOwnerRawZJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (o:Owner)(ho:o∈actualExplicitMasterLocalOwnersJan02 anchor σ ls):
    (MasterMandatory o).raw⊆actualExplicitMasterTraceRawJan02 anchor σ ls ∧
    (MasterMandatory o).z⊆actualExplicitMasterTraceZJan02 anchor σ ls:=by
  classical
  let p:=actualExplicitMasterLocalRepresentativeJan02 anchor σ ls
  have hp:=actualExplicitMasterLocalRepresentativeMemJan02 anchor σ ls
  have ha:=(Finset.mem_filter.mp hp).2.1
  obtain ⟨k,hk,hko⟩:=actualExplicitMasterTraceOwnerKeyJan02 anchor σ ls o ho
  have hr:(MasterMandatory o).raw⊆(GlobalTable p).keyRaw k:=by
    unfold actualExplicitTrueGlobalMasterRecordJan02
    apply actualExplicitCompleteGlobalMandatoryRawJan02
    · exact hko
    · exact ha
  have hz:(MasterMandatory o).z⊆(GlobalTable p).keyZ k:=by
    unfold actualExplicitTrueGlobalMasterRecordJan02
    apply actualExplicitCompleteGlobalMandatoryZJan02
    · exact hko
    · exact ha
  exact ⟨fun e he=>Finset.mem_biUnion.mpr ⟨k,hk,hr he⟩,
    fun i hi=>Finset.mem_biUnion.mpr ⟨k,hk,hz hi⟩⟩

/-- Each actual mandatory raw-energy structural packet, affine
current standardized endpoints, or profile/likelihood test is
in the SAME trace's own retained Used. This is not class-wide. -/
theorem actualExplicitMasterTraceMandatoryQueryRawZJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (o:Owner)(ho:o∈actualExplicitMasterLocalOwnersJan02 anchor σ ls)
    (q:PhysicalMandatory (F:=F)(B:=Bf)(C:=Cc)(K0:=RegisteredComplement M.val)
      (De:=Link N.val)(Tag:=ActualOldReverseLikelihoodKey432 M.val)
      (Pr:=ActualOldOwnerProfileKey432 F Bf N.val) OG.selected)
    (hq:q∈originalFullMandatoryQueries851 OG.sites OG.r OG.kind OG.anchors o):
    (MasterMandCore q).raw⊆actualExplicitMasterTraceRawJan02 anchor σ ls ∧
    (MasterMandCore q).z⊆actualExplicitMasterTraceZJan02 anchor σ ls:=by
  have hO:=actualExplicitMasterTraceOwnerRawZJan02 anchor σ ls o ho
  have hQ:=actualExplicitMasterMandatoryQueryInOwnerJan02
    (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
    (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
    (anchorsTag:=anchorsTag)(covered:=covered)(pot:=pot)(mandatoryExtra:=mandatoryExtra) o q hq
  exact ⟨hQ.1.trans hO.1,hQ.2.1.trans hO.2⟩
