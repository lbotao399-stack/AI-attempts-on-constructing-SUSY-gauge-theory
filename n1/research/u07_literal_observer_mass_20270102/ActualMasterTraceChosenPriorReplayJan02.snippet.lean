/- Insert in direct master after TracePriorGroupedLocal with
ActualMasterTracePriorOrderJan02 and ActualAssignedChosenReadsReplayJan02.
Only the actual previous emitted per-q locality induction remains
a physical premise. No equality of unchosen entire prior polynomial. -/

theorem actualExplicitMasterTraceSelectedPriorCoeffLocalJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (z z':(Aσ anchor σ).used→ℝ)
    (h:∀i:actualExplicitMasterTraceNestedUsedJan02 anchor σ ls,z i.val=z' i.val)
    (hNames:Function.Injective regionNames)
    (hPrevLocal:∀U U' q,q∈priorShape.keys→∀I B,
      (∀r0∈priorShape.reads q I,∀l:Link N.val,
        (.raw l:Read)∈priorDecode r0→U l=U' l)→
      priorRaw U q I B=priorRaw U' q I B)
    (i:Fin GlobalRoles.length)(hi:i∈actualExplicitMasterSelectedRoleOrdinalsJan02 σ):
    let p:=actualExplicitMasterLocalRepresentativeJan02 anchor σ ls
    let g:=actualExplicitMasterCertifiedLocalGuardJan02 anchor σ ls
    let Tz:=fun x=>actualOldOccupiedPhysicalGuardedPrior432 (Aσ anchor σ) (fun e:E=>mult (.inl e))
      g v.t χHard χInt (allClassMargins anchor σ ls) P x
    actualOutputCoefficient (actualExplicitMasterFirstAtJan02 p i).2.1
      (actualOldLaterPhysicalRoleEntry432 DMn.shape SLMn.shape mult (Tz z)
        (GlobalRoles.get i) (actualExplicitMasterFirstAtJan02 p i).2.2)=
    actualOutputCoefficient (actualExplicitMasterFirstAtJan02 p i).2.1
      (actualOldLaterPhysicalRoleEntry432 DMn.shape SLMn.shape mult (Tz z')
        (GlobalRoles.get i) (actualExplicitMasterFirstAtJan02 p i).2.2):=by
  classical
  dsimp only
  let p:=actualExplicitMasterLocalRepresentativeJan02 anchor σ ls
  let k:=RoleKeyAt i
  let t:=actualExplicitMasterFirstAtJan02 p i
  let g:=actualExplicitMasterCertifiedLocalGuardJan02 anchor σ ls
  obtain ⟨hk,ht⟩:=actualExplicitMasterTraceFirstAtOwnerJan02 σ p i hi
  have hre:=actualOldPregraphIndexedRoleGasKey_decode432 DMn.shape SLMn.shape
    mult Bset Kset O globalOrder i
  cases hr:GlobalRoles.get i with
  | inl e=>
    have he:e∈actualExplicitMasterSelectedEJan02 σ:=by
      apply Finset.mem_filter.mpr
      exact ⟨List.mem_toFinset.mpr (List.mem_filterMap.mpr
        ⟨GlobalRoles.get i,List.get_mem _ _,by simp [hr]⟩),⟨k,hk,hre.trans (congrArg some hr)⟩⟩
    have hg:=actualExplicitMasterTraceEGuardsLocalJan02 anchor σ ls z z' h e he
    have hp:=actualExplicitMasterTracePriorGroupedLocalJan02 anchor σ ls z z' h hNames
      k hk t ht i.isLt (.inl e.1) (by simp [t,actualExplicitMasterFirstAtJan02,hr])
      hPrevLocal
    simp only [actualOldLaterPhysicalRoleEntry432,actualOldOccupiedPhysicalGuardedPrior432,
      actualOldOccupiedGuardedPrior432,actualOldOccupiedPhysicalGuard432,actualOldEmittedNextPriorBank432]
    rw [hg.1,hg.2.1,hg.2.2]
    apply actualChosenGuardedECoeffReplayJan02
    rw [actualOldEmittedRoleExterior_coeff432,actualOldEmittedRoleExterior_coeff432]
    exact hp
  | inr r0=>
    cases r0 with
    | inl o=>
      simp only [actualOldLaterPhysicalRoleEntry432,actualOldOccupiedPhysicalGuardedPrior432,
        actualOldOccupiedGuardedPrior432]
    | inr q=>
      have hKq:q∈Kset:=by
        have hd:=hre.trans (congrArg some hr)
        rcases k with ⟨kk,hkk⟩
        unfold actualOldComponentInheritedRole432 at hd
        split at hd <;> simp_all [actualOccupiedSelectedBank]
      have hq:q∈actualExplicitMasterSelectedKJan02 σ:=
        Finset.mem_filter.mpr ⟨hKq,k,hk,hre.trans (congrArg some hr)⟩
      have hg:=actualExplicitMasterTraceKGuardsLocalJan02 anchor σ ls z z' h q hq
      have hp:=actualExplicitMasterTracePriorGroupedLocalJan02 anchor σ ls z z' h hNames
        k hk t ht i.isLt (.inr q) (by simp [t,actualExplicitMasterFirstAtJan02,hr]) hPrevLocal
      simp only [actualOldLaterPhysicalRoleEntry432,actualOldOccupiedPhysicalGuardedPrior432,
        actualOldOccupiedGuardedPrior432,actualOldOccupiedPhysicalGuard432,actualOldEmittedNextPriorBank432]
      rw [hg.1,hg.2]
      apply actualChosenGuardedKCoeffReplayJan02
      rw [actualOldEmittedRoleExterior_coeff432,actualOldEmittedRoleExterior_coeff432]
      exact hp

/-- The actual canonical selected first lists all align with the
literal local original role projection. The old recursive chosen
provenance is compared using only its selected scalar reads. -/
theorem actualExplicitMasterTraceChosenPriorLocalJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (z z':(Aσ anchor σ).used→ℝ)
    (h:∀i:actualExplicitMasterTraceNestedUsedJan02 anchor σ ls,z i.val=z' i.val)
    (hNames:Function.Injective regionNames)
    (hPrevLocal:∀U U' q,q∈priorShape.keys→∀I B,
      (∀r0∈priorShape.reads q I,∀l:Link N.val,
        (.raw l:Read)∈priorDecode r0→U l=U' l)→
      priorRaw U q I B=priorRaw U' q I B)
    (odd:Mark→Bool):
    let p:=actualExplicitMasterLocalRepresentativeJan02 anchor σ ls
    let g:=actualExplicitMasterCertifiedLocalGuardJan02 anchor σ ls
    let Tz:=fun x=>actualOldOccupiedPhysicalGuardedPrior432 (Aσ anchor σ)
      (fun e:E=>mult (.inl e)) g v.t χHard χInt (allClassMargins anchor σ ls) P x
    let I:=ActualExplicitProvenanceChainFiberJan02.basisUnion
      ((actualExplicitMasterLocalFirstTraceJan02 anchor σ p).map (fun t=>t.2.2))
    actualOldInheritedChosenProvenance432 odd
      ((LocalRoles σ).map (actualOldLaterPhysicalRoleEntry432 DMn.shape SLMn.shape mult (Tz z)))
      I (actualExplicitMasterLocalMarkChainJan02 anchor σ p)
      (actualExplicitMasterLocalIncomingBasisJan02 anchor σ p)
      (actualExplicitMasterLocalBasisChainJan02 anchor σ p)=
    actualOldInheritedChosenProvenance432 odd
      ((LocalRoles σ).map (actualOldLaterPhysicalRoleEntry432 DMn.shape SLMn.shape mult (Tz z')))
      I (actualExplicitMasterLocalMarkChainJan02 anchor σ p)
      (actualExplicitMasterLocalIncomingBasisJan02 anchor σ p)
      (actualExplicitMasterLocalBasisChainJan02 anchor σ p):=by
  dsimp only
  apply actualChosenProvenanceReplayJan02
  · simp
  · let p:=actualExplicitMasterLocalRepresentativeJan02 anchor σ ls
    let g:=actualExplicitMasterCertifiedLocalGuardJan02 anchor σ ls
    let Tz:=fun x=>actualOldOccupiedPhysicalGuardedPrior432 (Aσ anchor σ)
      (fun e:E=>mult (.inl e)) g v.t χHard χInt (allClassMargins anchor σ ls) P x
    let R:=(actualExplicitMasterSelectedRoleOrdinalsJan02 σ).map
      (fun i=>(GlobalRoles.get i,(actualExplicitMasterFirstAtJan02 p i).2))
    have hu:R.map Prod.fst=LocalRoles σ:=by
      simp [R,List.map_map,Function.comp_def,actualExplicitMasterTraceRoleOrderJan02]
    have hb:R.map (fun t=>t.2.1)=(actualExplicitMasterLocalFirstTraceJan02 anchor σ p).map (fun t=>t.2.1):=by
      rw [actualExplicitMasterTraceFirstOrderedJan02]
      simp [R,List.map_map,Function.comp_def]
    have hc:R.map (fun t=>t.2.2)=(actualExplicitMasterLocalFirstTraceJan02 anchor σ p).map (fun t=>t.2.2):=by
      rw [actualExplicitMasterTraceFirstOrderedJan02]
      simp [R,List.map_map,Function.comp_def]
    unfold actualExplicitMasterLocalMarkChainJan02 actualExplicitMasterLocalBasisChainJan02
    rw [←hb,←hc,←hu]
    simp only [←List.map_map,Function.comp_def]
    rw [actualChosenReadFromFirstJan02,actualChosenReadFromFirstJan02]
    unfold R
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro i hi
    exact actualExplicitMasterTraceSelectedPriorCoeffLocalJan02 anchor σ ls z z' h hNames hPrevLocal i hi
