/-! INSERT into the literal current master just after
actualExplicitMasterShortProfileBaseRawMonoJan02.
Structural proof: all additional raw reads of the padded
column source are genuinely frozen UF, never active new fine
arguments. No recursive own-window population is required.
Native replay pending. -/

theorem actualExplicitMasterPaddedColumnRawFrozenJan02(q:Link N.val×Fin 3)
    (e:Link N.val)
    (he:e∈(actualOldAffinePaddedColumnFullCurrent432 T cut sites r Tree C.cutC wMaster v.tc v.rsel q).raw):
    actualFrozenLink sites C.gaugeStep.L r Tree e=true:=by
  classical
  have hL:∀(a:ActualOldAllChannelInputRow432 N M)(j:Link N.val×Fin 3),
      (actualOldAffineLRead432 T cut a j).frozen=∅:=by
    intro a j
    unfold actualOldAffineLRead432
    split <;> rfl
  have hF:∀a:ActualOldAllChannelInputRow432 N M,
      (actualOldAffineFRead432 T C.cutC cut sites r Tree v.tc v.rsel a).frozen=
        actualOldAffineFrozenPotential432 T cut sites r Tree a:=by
    intro a
    simp [actualOldAffineFRead432,actualOldAffineOffsetRead432,
      actualOldAffinePacketUnion432,actualOldAffinePacketBiUnion432,hL]
  have hPrim:∀j:Link N.val×Fin 3,
      e∈(actualOldAffineWindowPrimitive432 T C.cutC cut sites r Tree v.tc v.rsel j).frozen→
      actualFrozenLink sites C.gaugeStep.L r Tree e=true:=by
    intro j hj
    simp only [actualOldAffineWindowPrimitive432,
      actualOldAffineColumnPrimitiveRead432,actualOldAffinePacketBiUnion432,
      Finset.mem_biUnion,actualOldAffinePacketUnion432,hF] at hj
    obtain ⟨a,ha,haf⟩:=hj
    have hf:e∈actualOldAffineFrozenPotential432 T cut sites r Tree a:=by
      simpa [hL] using haf
    exact (Finset.mem_filter.mp hf).2
  simp only [actualOldAffinePaddedColumnFullCurrent432,actualOldAffinePacketCurrent432,
    actualOldCurrentReadPacketUnion432,Finset.union_empty,
    actualOldAffinePacketBiUnion432,Finset.mem_biUnion] at he
  obtain ⟨j,hj,hej⟩:=he
  exact hPrim j hej

/-- Same independent fine profile arguments after original one-shot
padded own-window extension. New frozen reads still belong to the
complete physical P.raw and candidate tests, but no new active
coordinate or z argument appears. -/
theorem actualExplicitMasterShortProfileBaseActiveRawEqJan02(P0:Packet):
    ((actualExplicitMasterShortProfileBaseJan02 P0).raw.filter
      (fun e=>activeMaster e=true))=(P0.raw.filter (fun e=>activeMaster e=true)):=by
  classical
  unfold actualExplicitMasterShortProfileBaseJan02
  let L:=(actualCorrectedProfileFineColumnsJan02 wMaster activeMaster P0).toList
  have H:∀(l:List (Link N.val×Fin 3))(A:Packet),
      ((l.foldl (fun acc c=>
        let Q:=actualOldAffinePaddedColumnFullCurrent432 T cut sites r Tree C.cutC wMaster v.tc v.rsel c
        actualOldCurrentReadPacketUnion432 acc {Q with z:=∅}) A).raw.filter
        (fun e=>activeMaster e=true))=(A.raw.filter (fun e=>activeMaster e=true)):=by
    intro l
    induction l with
    | nil=>intro A;rfl
    | cons c l ih=>
      intro A
      simp only [List.foldl_cons]
      rw [ih]
      ext e
      simp only [actualOldCurrentReadPacketUnion432,Finset.mem_filter,Finset.mem_union]
      constructor
      · rintro ⟨he,ha⟩
        rcases he with he|he
        · exact ⟨he,ha⟩
        · have hf:=actualExplicitMasterPaddedColumnRawFrozenJan02 c e he
          simp [actualActiveLink,hf] at ha
      · rintro ⟨he,ha⟩
        exact ⟨Or.inl he,ha⟩
  exact H L P0

theorem actualExplicitMasterShortProfileBaseFineArgsEqJan02(P0:Packet):
    actualCorrectedProfileFineArgsJan02 wMaster activeMaster
      (actualExplicitMasterShortProfileBaseJan02 P0)=
        actualCorrectedProfileFineArgsJan02 wMaster activeMaster P0:=by
  unfold actualCorrectedProfileFineArgsJan02
  rw [actualExplicitMasterShortProfileBaseActiveRawEqJan02,
    actualExplicitMasterShortProfileBaseZEqJan02]

/-- On the genuine no-frozen short branch, every added raw
column-source read is impossible; previous raw is unchanged.
The physical held copied dependencies are still enlarged. -/
theorem actualExplicitMasterShortProfileBaseNoFrozenRawEqJan02(P0:Packet)
    (hNF:∀e∈(actualExplicitMasterShortProfileBaseJan02 P0).raw,
      actualFrozenLink sites C.gaugeStep.L r Tree e=false):
    (actualExplicitMasterShortProfileBaseJan02 P0).raw=P0.raw:=by
  classical
  apply Finset.Subset.antisymm _ (actualExplicitMasterShortProfileBaseRawMonoJan02 P0)
  intro e he
  by_contra hp
  have H:∀(l:List (Link N.val×Fin 3))(A:Packet),
      e∈(l.foldl (fun acc c=>
        let Q:=actualOldAffinePaddedColumnFullCurrent432 T cut sites r Tree C.cutC wMaster v.tc v.rsel c
        actualOldCurrentReadPacketUnion432 acc {Q with z:=∅}) A).raw→
      e∉A.raw→actualFrozenLink sites C.gaugeStep.L r Tree e=true:=by
    intro l
    induction l with
    | nil=>intro A he hA;exact False.elim (hA he)
    | cons c l ih=>
      intro A he hA
      let Q:=actualOldAffinePaddedColumnFullCurrent432 T cut sites r Tree C.cutC wMaster v.tc v.rsel c
      by_cases hQ:e∈Q.raw
      · exact actualExplicitMasterPaddedColumnRawFrozenJan02 c e hQ
      · exact ih (actualOldCurrentReadPacketUnion432 A {Q with z:=∅}) he
          (by simp [actualOldCurrentReadPacketUnion432,hA,hQ])
  have hf:=H (actualCorrectedProfileFineColumnsJan02 wMaster activeMaster P0).toList P0 he hp
  rw [hNF e he] at hf
  exact Bool.false_ne_true hf
