/- Insert after TraceFixedRoleAgree in the direct master. Actual
selected comparison word read membership in the same owner,
then exact physical fine/repair agreement on its decoder.
Requires the fixed-region numeric/word receivers; source-only. -/
theorem actualExplicitMasterTraceSelectedRegionReadJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (hNames:Function.Injective regionNames)
    (i:Fin regionsM.reverse.length)
    (hi:globalRegionKey (regionsM.reverse.get i).1∈σ.members)
    (t:Read)(ht:t∈actualExplicitMasterRegionReadJan02 m prior FcM VscM regionOf rFc rVsc query
      (revRegion i) (regionSelections (revRegion i))
      (actualExplicitMasterRegionOrdinalTotalJan02
        (actualExplicitMasterLocalRepresentativeJan02 anchor σ ls) i)):
    t∈(GlobalTable (actualExplicitMasterLocalRepresentativeJan02 anchor σ ls)).keyRead
      (globalRegionKey (regionsM.reverse.get i).1):=by
  classical
  let p:=actualExplicitMasterLocalRepresentativeJan02 anchor σ ls
  let k:=globalRegionKey (regionsM.reverse.get i).1
  have hp:=(Finset.mem_filter.mp (actualExplicitMasterLocalRepresentativeMemJan02 anchor σ ls)).2.1
  have hv:=actualExplicitMasterGlobalBranchValidJan02 p hp
  have hm:actualOldProvenancePhysicalMatch432 WMaster (ga p) (gc p) (gd p):=by
    unfold actualExplicitTrueGlobalMasterRecordJan02 actualExplicitCompleteGlobalBranchJan02 at hp
    split at hp
    · exact hp.2
    · exact False.elim hp
  rw [actualExplicitMasterTraceCompleteReadEqJan02 p k hv hm hNames]
  let w:ActualOldPricedNumberedWord432 (Slot N.val) Read Unit:=
    ((regionsM.reverse.get i).2.get ⟨(actualExplicitMasterRegionOrdinalTotalJan02 p i).val,by
      rw [actualExplicitMasterReverseRegionRowJan02]
      simpa [actualExplicitMasterRegionStructuralWordsJan02] using
        (actualExplicitMasterRegionOrdinalTotalJan02 p i).isLt⟩)
  have hw:t∈(w.word ()).reads:=by
    unfold w
    rw [actualExplicitMasterReverseRegionRowJan02]
    simpa [actualExplicitMasterRegionStructuralWordsJan02] using ht
  have hwin:((regionsM.reverse.get i).1,w)∈
      ((actualExplicitGlobalOwnerTraceJan02 p k).regions.filterMap
        actualExplicitMasterTraceRegionWordJan02):=by
    unfold actualExplicitGlobalOwnerTraceJan02
    apply List.mem_filterMap.mpr
    let n:=actualExplicitMasterRegionOrdinalTotalJan02 p i
    refine ⟨(i.val,n.val),?_,?_⟩
    · apply List.mem_filterMap.mpr
      exact ⟨i,List.mem_finRange.mpr i.isLt,by
        simp [k,n,actualExplicitMasterRegionOrdinalTotalJan02]⟩
    · unfold actualExplicitMasterTraceRegionWordJan02 w
      simp [List.getElem?_eq_getElem,n]
  have ht0:t∈actualExplicitMasterTraceComparisonReadsJan02
      (actualExplicitGlobalOwnerTraceJan02 p k):=by
    unfold actualExplicitMasterTraceComparisonReadsJan02
    -- Chronological order is reversed, but original membership
    -- is the same. No selected numerical coefficient is used.
    rw [List.filterMap_reverse]
    exact List.mem_flatMap.mpr ⟨_,by simpa using hwin,hw⟩
  unfold actualExplicitMasterTraceCompleteReadJan02
  simp [ht0]

/-- Both actual hybrid endpoints are supplied by the current
corrected field source on its true declared complete reads. -/
theorem actualExplicitMasterClassRegionalFineLocalJan02(anchor:Key)(σ:Signature)
    (z z':(Aσ anchor σ).used→ℝ)(e:Paper.Lattice N×Fin 4)
    (h:∀t∈rFc e,agreeBetweenσ anchor σ z z' t):
    Fcσ anchor σ z e=Fcσ anchor σ z' e:=by
  exact (actualMaskedFieldAgreement_of_original_reads N M C.gaugeStep.L C.cutF C.cutC
    assigned F0 d0 χ ((Aσ anchor σ).rawNative z) ((Aσ anchor σ).rawNative z')
    (Vsσ anchor σ z) (Vsσ anchor σ z') Us Us
    raw repaired assignment colRead incoming coarse
    (fun e b hb=>List.mem_append_right _ hb)
    (hRawBetweenσ anchor σ z z') (hRepairBetweenσ anchor σ z z')
    (hRepairBetweenσ anchor σ z z') (fun _ _=>rfl)).compatible e h

theorem actualExplicitMasterClassRegionalRepairLocalJan02(anchor:Key)(σ:Signature)
    (z z':(Aσ anchor σ).used→ℝ)(e:Paper.Lattice N×Fin 4)
    (h:∀t∈rVsc e,agreeBetweenσ anchor σ z z' t):
    Vscσ anchor σ z e=Vscσ anchor σ z' e:=by
  exact (actualMaskedFieldAgreement_of_original_reads N M C.gaugeStep.L C.cutF C.cutC
    assigned F0 d0 χ ((Aσ anchor σ).rawNative z) ((Aσ anchor σ).rawNative z')
    (Vsσ anchor σ z) (Vsσ anchor σ z') Us Us
    raw repaired assignment colRead incoming coarse
    (fun e b hb=>List.mem_append_right _ hb)
    (hRawBetweenσ anchor σ z z') (hRepairBetweenσ anchor σ z z')
    (hRepairBetweenσ anchor σ z z') (fun _ _=>rfl)).incoming e h

theorem actualExplicitMasterTraceSelectedRegionWordLocalJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (z z':(Aσ anchor σ).used→ℝ)
    (h:∀i:actualExplicitMasterTraceNestedUsedJan02 anchor σ ls,z i.val=z' i.val)
    (hNames:Function.Injective regionNames)
    (i:Fin regionsM.reverse.length)
    (hi:globalRegionKey (regionsM.reverse.get i).1∈σ.members):
    let p:=actualExplicitMasterLocalRepresentativeJan02 anchor σ ls
    actualExplicitMasterClassRegionWordJan02 anchor σ (revRegion i)
      (actualExplicitMasterRegionOrdinalTotalJan02 p i) z=
    actualExplicitMasterClassRegionWordJan02 anchor σ (revRegion i)
      (actualExplicitMasterRegionOrdinalTotalJan02 p i) z':=by
  dsimp only
  let p:=actualExplicitMasterLocalRepresentativeJan02 anchor σ ls
  apply actualFixedRegionPhysicalWordReplayJan02 m prior FcM VscM regionOf rFc rVsc query
    (revRegion i) (regionSelections (revRegion i)) (Fcσ anchor σ) (Vscσ anchor σ)
    z z' (actualExplicitMasterClassRegionalFineLocalJan02 anchor σ z z')
    (actualExplicitMasterClassRegionalRepairLocalJan02 anchor σ z z')
    actualExplicitRegionalFineReadNonemptyJan02 actualExplicitRegionalRepairReadNonemptyJan02
  rw [actualExplicitMasterClassRegionReadsJan02]
  intro t ht
  apply actualExplicitMasterTraceFixedRoleAgreeJan02 anchor σ ls z z' h
    (globalRegionKey (regionsM.reverse.get i).1) hi t
  exact actualExplicitMasterTraceSelectedRegionReadJan02 anchor σ ls hNames i hi t ht

/-- Original local total word roster retains exactly the same
selected ordinal sequence, each word incl. raw reads and
pointwise price equal. The whole Unit price object is equal,
not inferred from the equality of its summed coefficient. -/
theorem actualExplicitMasterTracePointLwLocalJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (z z':(Aσ anchor σ).used→ℝ)
    (h:∀i:actualExplicitMasterTraceNestedUsedJan02 anchor σ ls,z i.val=z' i.val)
    (hNames:Function.Injective regionNames):
    let p:=actualExplicitMasterLocalRepresentativeJan02 anchor σ ls
    actualExplicitMasterLocalPointLwTotalJan02 anchor σ p z=
      actualExplicitMasterLocalPointLwTotalJan02 anchor σ p z':=by
  dsimp only
  unfold actualExplicitMasterLocalPointLwTotalJan02 actualExplicitMasterLocalPointWordsTotalJan02
  congr 2
  apply congrArg List.reverse
  apply List.map_congr_left
  intro i hi
  have he:=actualExplicitMasterTraceSelectedRegionWordLocalJan02 anchor σ ls z z' h hNames i
    (List.mem_filter.mp hi).2
  rw [he]
