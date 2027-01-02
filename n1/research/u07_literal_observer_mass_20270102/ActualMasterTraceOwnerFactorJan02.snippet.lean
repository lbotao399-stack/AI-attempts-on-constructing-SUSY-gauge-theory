/- Insert in direct master after trace raw/explicit-Z and
HeldRadiusRawOrZLocal, and before TraceOwnerBaseLocal. Imports:
ActualMandatoryOwnerReplayJan02, ActualMandatoryRawSixReplayJan02,
ActualMandatoryAffineReplayJan02, ActualMandatoryProfileReplayJan02,
ActualMandatoryLikelihoodReadCrosswalkJan02. Original actual owner
values and Used unchanged. Source candidate; no full strict coimport. -/

theorem actualExplicitMasterTraceOwnerFactorLocalJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (z z':(Aσ anchor σ).used→ℝ)
    (h:∀i:actualExplicitMasterTraceNestedUsedJan02 anchor σ ls,z i.val=z' i.val)
    (o:Owner)(ho:o∈actualExplicitMasterLocalOwnersJan02 anchor σ ls):
    actualOldReverseSelectedOwnerFactor432 OG
      (actualExplicitMasterLocalOwnerValuesJan02 anchor σ) β o z=
    actualOldReverseSelectedOwnerFactor432 OG
      (actualExplicitMasterLocalOwnerValuesJan02 anchor σ) β o z':=by
  classical
  let A:=Aσ anchor σ
  let OV:=actualExplicitMasterLocalOwnerValuesJan02 anchor σ
  let X:=actualExplicitFreshOwnerMovingInputJan02 A
  have hRaw:∀ e∈actualExplicitMasterTraceRawJan02 anchor σ ls,
      A.rawNative z e=A.rawNative z' e:=
    fun e he=>actualExplicitMasterTraceRawLocalJan02 anchor σ ls z z' h e he
  have hZ:∀ i∈actualExplicitMasterTraceZJan02 anchor σ ls,
      actualHeldCompletion A.used z unused i=actualHeldCompletion A.used z' unused i:=
    fun i hi=>actualExplicitMasterTraceExplicitLocalJan02 anchor σ ls z z' h i hi
  apply XuGap.ActualGeneratedComponentIntegrated851.actualMandatoryOwnerReplayJan02
  · intro e he p hp
    have hr:=(actualExplicitMasterTraceMandatoryQueryRawZJan02 anchor σ ls o ho (.inl e) he).1
    change rawValue (X z e.val.1).eval p=rawValue (X z' e.val.1).eval p
    apply actualMandatoryRawSixReplayJan02 (I:=Act) G a b hδ
      (actualOldDiagonalHistory432 C.gaugeHs) C.gaugeStep C.row v cut C.cutF C.cutC
      (A.rawNative z) (A.rawNative z') A.Ubar V e.val.1 p
    intro l hl
    apply hRaw l (hr _ ?_)
    -- Core .raw for a raw energy is RawEnergyCore union the
    -- additional complete mandatory predictor query packet.
    unfold actualExplicitMasterMandatoryQueryCoreJan02
    simp only [hp,actualOldCurrentReadPacketUnion432]
    exact Finset.mem_union_left _ hl
  · intro e he a0 ha0
    have hz:=(actualExplicitMasterTraceMandatoryQueryRawZJan02 anchor σ ls o ho (.inl e) he).2
    change actualOldReverseHeldWeightedAffineCurrent432 A z e.val.1 a0=
      actualOldReverseHeldWeightedAffineCurrent432 A z' e.val.1 a0
    apply actualMandatoryAffineCurrentReplayJan02 (T:=T)(cut:=cut)
    · intro q hq
      exact actualExplicitSelectedLQOutsideJan02 S.template V T v cut Qcopy
        sites r UF dchart cfrozen χfrozen (e.val.1,a0) q hq
    · intro i hi
      apply hZ i (hz _ ?_)
      -- Genuine active col loc i and actual possible row:
      -- exactly P=active potential, all colors retained.
      have hact:actualActiveLink sites C.gaugeStep.L r Tree (wMaster.loc i).1=true:=by
        simpa [actualOldOrdinaryNativeWindows432,actualOldOrdinaryActiveCols432] using i.property
      have hp:(wMaster.loc i)∈actualOldAffineActivePotential432 T cut sites r Tree (e.val.1,a0):=
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hi,hact⟩,Finset.mem_univ _⟩
      unfold actualExplicitMasterMandatoryQueryCoreJan02
      simp only [ha0,actualOldAffinePacketCurrent432,actualOldAffineCurrentRowRead432,
        actualOldAffinePacketUnion432,Finset.mem_filter,Finset.mem_univ,true_and]
      exact Finset.mem_union_right _ hp
  · intro e he a0 ha0
    rfl
  · intro d hd
    rfl
  · intro t ht
    have hr:=(actualExplicitMasterTraceMandatoryQueryRawZJan02 anchor σ ls o ho
      (.inr (.inr (.inl t))) ht).1
    change actualOldNativeRawReverseLikelihoodKey432 G (A.rawNative z) a b t=
      actualOldNativeRawReverseLikelihoodKey432 G (A.rawNative z') a b t
    apply actualMandatoryLikelihoodRawReplayJan02 G
    intro l hl
    apply hRaw l (hr _ ?_)
    rcases t with ⟨y,ot⟩
    cases ot <;> exact hl
  · intro pr hp
    have hq:=actualExplicitMasterTraceMandatoryQueryRawZJan02 anchor σ ls o ho
      (.inr (.inr (.inr pr))) hp
    change actualOldOwnerProfileValue432 (X z actualFirstIdentityChannel432)
      χowner rho δ W cchart Sf Sn covered (actualOldIncomingFlagBad432 (A.rawNative z) v.t)
      (actualActiveLink sites C.gaugeStep.L r Tree) (actualOldOccupiedHeldPhysicalRadius432 A z) pr =
      actualOldOwnerProfileValue432 (X z' actualFirstIdentityChannel432)
      χowner rho δ W cchart Sf Sn covered (actualOldIncomingFlagBad432 (A.rawNative z') v.t)
      (actualActiveLink sites C.gaugeStep.L r Tree) (actualOldOccupiedHeldPhysicalRadius432 A z') pr
    apply actualMandatoryProfileReplayJan02
    · rfl
    · intro f hf
      subst pr
      -- X identity-channel physical raw group, literal registered face.
      change plaquetteGroup (actualOldOrdinarySignedNativeField432 N C.cutF (A.rawNative z)
        actualFirstIdentityChannel432) f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)=
        plaquetteGroup (actualOldOrdinarySignedNativeField432 N C.cutF (A.rawNative z')
        actualFirstIdentityChannel432) f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)
      rw [actualOldOrdinarySignedNativeFieldIdentity432,actualOldOrdinarySignedNativeFieldIdentity432]
      have hr:∀l∈rawFacePhysicalReads432 (f.1,orderedFaceAxis f.2 0,orderedFaceAxis f.2 1),
          A.rawNative z l=A.rawNative z' l:=fun l hl=>hRaw l (hq.1 hl)
      unfold plaquetteGroup
      rw [hr _ (by simp [rawFacePhysicalReads432]),hr _ (by simp [rawFacePhysicalReads432]),
        hr _ (by simp [rawFacePhysicalReads432]),hr _ (by simp [rawFacePhysicalReads432])]
    · intro b0 hb0
      subst pr
      have hr:∀l∈rawBondCompleteReads432 G b0,A.rawNative z l=A.rawNative z' l:=
        fun l hl=>hRaw l (hq.1 hl)
      have hQ:rawPredictor432 G (A.rawNative z) a b hδ b0=
          rawPredictor432 G (A.rawNative z') a b hδ b0:=
        (rawBondAndLikelihoodReadEq432 G (A.rawNative z) (A.rawNative z') a b hδ b0 hr).1
      change actualOldOrdinarySignedNativeField432 M C.cutC V actualFirstIdentityChannel432 b0 *
        (actualOldOrdinarySignedNativeField432 M C.cutC (rawPredictor432 G (A.rawNative z) a b hδ)
          actualFirstIdentityChannel432 b0)⁻¹=
        actualOldOrdinarySignedNativeField432 M C.cutC V actualFirstIdentityChannel432 b0 *
        (actualOldOrdinarySignedNativeField432 M C.cutC (rawPredictor432 G (A.rawNative z') a b hδ)
          actualFirstIdentityChannel432 b0)⁻¹
      simp only [actualOldOrdinarySignedNativeFieldIdentity432,hQ]
    · intro x hx hcovered
      subst pr
      exact actualOldIncomingFlagCompleteReadEq432 (A.rawNative z) (A.rawNative z') v.t x
        (fun l hl=>hRaw l (hq.1 hl))
    · intro e he hact
      subst pr
      let q:Link N.val×Fin 3:=(e,0)
      have hqA:q∈actualOldOrdinaryActiveCols432 N M C.gaugeStep.L sites r Tree:=by
        simp [actualOldOrdinaryActiveCols432,q,hact]
      let i:Act:=⟨q,hqA⟩
      have hi:i∈actualExplicitMasterTraceZJan02 anchor σ ls:=by
        apply hq.2
        -- Default coordinate link is {e}; exact physical used
        -- preimage includes every genuine active color.
        simp [actualExplicitMasterMandatoryQueryCoreJan02,actualOldCurrentDefaultCoordinateLink432,
          actualOldCurrentPhysicalCoordinateUsed432,actualOldUsedCoordinates_mem432,i,q]
      exact actualExplicitMasterTraceHeldRadiusRawOrZLocalJan02 anchor σ ls z z' h e
        (Or.inr ⟨i,hi,rfl⟩)
    · intro e he hact
      subst pr
      let q:Link N.val×Fin 3:=(e,0)
      have hqA:q∈actualOldOrdinaryActiveCols432 N M C.gaugeStep.L sites r Tree:=by
        simp [actualOldOrdinaryActiveCols432,q,hact]
      let i:Act:=⟨q,hqA⟩
      have hi:i∈actualExplicitMasterTraceZJan02 anchor σ ls:=by
        apply hq.2
        simp [actualExplicitMasterMandatoryQueryCoreJan02,actualOldCurrentDefaultCoordinateLink432,
          actualOldCurrentPhysicalCoordinateUsed432,actualOldUsedCoordinates_mem432,i,q]
      exact actualExplicitMasterTraceHeldRadiusRawOrZLocalJan02 anchor σ ls z z' h e
        (Or.inr ⟨i,hi,rfl⟩)
  · rfl
