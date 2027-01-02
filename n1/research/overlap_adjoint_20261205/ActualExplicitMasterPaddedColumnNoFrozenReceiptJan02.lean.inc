/-! INSERT after ActualExplicitMasterPaddedColumnRawFrozenJan02
in the current master. Inverse direction: the actual selected
active incidence forces every possible frozen argument of
that row into the exact registered window packet. Source-only. -/

theorem actualExplicitMasterPaddedColumnContainsFrozenJan02
    (q j:Link N.val×Fin 3)(a:ActualOldAllChannelInputRow432 N M)
    (e:Link N.val)
    (hj:j∈(actualOldReversePhysicalAllWindows432 (N:=N) C.gaugeStep.L r).patch q)
    (ha:actualOldAffineRowSelected432 T cut sites r Tree a=true)
    (hpot:j∈actualOldAffineActivePotential432 T cut sites r Tree a)
    (he:e∈actualOldAffinePotentialPhysical432 T cut a)
    (hF:actualFrozenLink sites C.gaugeStep.L r Tree e=true):
    e∈(actualOldAffinePaddedColumnFullCurrent432 T cut sites r Tree C.cutC wMaster v.tc v.rsel q).raw:=by
  classical
  have hf:e∈actualOldAffineFrozenPotential432 T cut sites r Tree a:=
    Finset.mem_filter.mpr ⟨he,hF⟩
  have hFRead:e∈(actualOldAffineFRead432 T C.cutC cut sites r Tree v.tc v.rsel a).frozen:=by
    unfold actualOldAffineFRead432
    dsimp only
    exact Finset.mem_union_right _ hf
  have hprim:e∈(actualOldAffineWindowPrimitive432 T C.cutC cut sites r Tree v.tc v.rsel j).frozen:=by
    unfold actualOldAffineWindowPrimitive432 actualOldAffineColumnPrimitiveRead432
    change e∈(Finset.univ.filter fun a0:ActualOldAllChannelInputRow432 N M=>
      actualOldAffineRowSelected432 T cut sites r Tree a0=true ∧
        j∈actualOldAffineActivePotential432 T cut sites r Tree a0).biUnion
      (fun a0=>(actualOldAffinePacketUnion432
        (actualOldAffineFRead432 T C.cutC cut sites r Tree v.tc v.rsel a0)
        (actualOldAffinePacketBiUnion432 (actualOldAffineActivePotential432 T cut sites r Tree a0)
          (actualOldAffineLRead432 T cut a0))).frozen)
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hpot⟩,
      Finset.mem_union_left _ hFRead⟩
  unfold actualOldAffinePaddedColumnFullCurrent432 actualOldAffinePacketCurrent432
  dsimp only
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,hj,hprim⟩)

/-- No-frozen admission of the complete actual padded window
therefore proves all physical potential links of ANY selected
active-touching row cannot be frozen. This is the needed
frozen-debit zero receipt for the corrected localRows. -/
theorem actualExplicitMasterPaddedColumnSelectedPotentialNoFrozenJan02
    (q j:Link N.val×Fin 3)(a:ActualOldAllChannelInputRow432 N M)
    (hj:j∈(actualOldReversePhysicalAllWindows432 (N:=N) C.gaugeStep.L r).patch q)
    (ha:actualOldAffineRowSelected432 T cut sites r Tree a=true)
    (hpot:j∈actualOldAffineActivePotential432 T cut sites r Tree a)
    (hNF:∀e∈(actualOldAffinePaddedColumnFullCurrent432 T cut sites r Tree C.cutC wMaster v.tc v.rsel q).raw,
      actualFrozenLink sites C.gaugeStep.L r Tree e=false)
    (e:Link N.val)(he:e∈actualOldAffinePotentialPhysical432 T cut a):
    actualFrozenLink sites C.gaugeStep.L r Tree e=false:=by
  cases hF:actualFrozenLink sites C.gaugeStep.L r Tree e
  · rfl
  · have hBad:=actualExplicitMasterPaddedColumnContainsFrozenJan02 q j a e hj ha hpot he hF
    have h:=hNF e hBad
    rw [hF] at h
    contradiction
