from pathlib import Path
import sys
P=Path(sys.argv[1]); s=P.read_text()
def once(a,b):
 global s
 assert s.count(a)==1, (s.count(a),a[:100])
 s=s.replace(a,b)
once('import ActualIntrinsicRegionStoredQueryRosterJan02','import ActualIntrinsicRegionStoredQueryRosterJan02\nimport ActualIntrinsicCorrectedAssignmentQueryJan02')
once('  actualRegionStoredPadQuerySiteReadsJan02 Xseed C.gaugeStep.L regionCutF bRegion e\n','''  actualRegionStoredPadQuerySiteReadsJan02 Xseed C.gaugeStep.L regionCutF bRegion e

/-- Original correctedFineRead assignment predicate: the
same selected declared pad at the literal centered input link.
Its support tokens are site-only; the raw Bad operands enter
the held packet below, not the repaired coarse read. -/
def actualExplicitMasterLiteralAssignmentReadsJan02(e:Link N.val):List Read:=
  actualIntrinsicAssignmentSiteReadsJan02 Xseed C.gaugeStep.L regionCutF bRegion e
''')
once('  assigned=actualExplicitMasterAssignedFromDeclaredJan02 seedIso ∧\n','  assigned=actualExplicitMasterAssignedFromDeclaredJan02 seedIso ∧\n  assignment=actualExplicitMasterLiteralAssignmentReadsJan02 ∧\n')
once('local notation "MasterPriorWithOrbit" l I cs j a b d bs choices=>fun k:Key=>','''/-- Actual assignment-decision operands of the *selected*
numbered paths. The shadow keeps precisely the original
finite path labels and only records the assignment callback.
No new role/weight, no inferred raw-to-predicate inverse. -/
def actualExplicitMasterAssignmentOperandLinksJan02(k:Key)(ords:List (ℕ×ℕ))
    (labels:List (ActualExplicitAbsoluteSlotLabelJan02
      (actualOldResolvedOpen432 N M WMaster).bank
      (actualOldResolvedPair432 N M WMaster).bank)):List (Link N.val):=by
  classical
  let wick:=labels.flatMap
    (actualIntrinsicAssignmentShadowWickOperandsJan02 F0 assigned m prior
      (fun _=>1) (fun _=>1) (fun _=>1) d0 χ ω
      raw repaired assignment colRead incoming coarse keep)
  let word:List (Link N.val):=
    ords.flatMap (fun t=>
      if h:t.1<regionsM.reverse.length then
        let j:Fin q:=⟨q-1-t.1,by
          have hh:t.1<q:=by simpa using h
          omega⟩
        if hi:t.2<(regionSelections j).choices.length then
          actualIntrinsicRegionWordAssignmentOperandsJan02 C.gaugeStep.L F0 assigned C.cutF
            m prior FcM VscM regionOf rFc rVsc query j (regionSelections j) ⟨t.2,hi⟩
        else []
      else [])
  let post:List (Link N.val):=match postKey k with
    | none=>[]
    | some (.inl p)=>
      let i:=actualOldNativeAuthorCoarseSlot432 M C.cutC p.1
      let j:=actualOldNativeAuthorCoarseSlot432 M C.cutC p.2.1
      actualIntrinsicAssignmentShadowGraphOperandsJan02 F0 assigned m prior
        (fun _=>1) (fun _=>1) (fun _=>1) d0 χ ω raw repaired assignment colRead incoming coarse
        (masterSlot i).1 (masterSlot j).1 p.2.2.val
    | some (.inr p)=>
      let i:=actualOldNativeAuthorCoarseSlot432 M C.cutC p.1
      match p.2 with
      | .inr rp=>actualIntrinsicRegionalScalarAssignmentOperandsJan02 C.gaugeStep.L F0 assigned
          C.cutF C.cutC Rin keepRi keepJi C.a C.gaugeHs priorScalar.σ C.spinStep
          FcM VscM regionOf i i rp
      | .inl bp=>match bp with
        | .inl (.inl (.inr lp))=>
          actualIntrinsicAssignmentShadowPairedContourOperandsJan02 F0 assigned m prior
            (fun _=>1) (fun _=>1) (fun _=>1) d0 χ ω raw repaired assignment colRead incoming coarse
            lp.val.val.1 lp.val.val.2 pairM
        | .inr ip=>
          actualIntrinsicAssignmentShadowIncomingScalarOperandsJan02 F0 assigned m
            (fun _=>1) (fun _=>1) (fun _=>1) d0 χ Rin keepRi keepJi priorScalar.σ i i ip
        | _=>[]
  exact wick++word++post

def actualExplicitMasterAssignmentOperandSeedsJan02(k:Key)(ords:List (ℕ×ℕ))
    (labels:List (ActualExplicitAbsoluteSlotLabelJan02
      (actualOldResolvedOpen432 N M WMaster).bank
      (actualOldResolvedPair432 N M WMaster).bank)):Finset RawSeedKey:=
  actualIntrinsicAssignmentOperandsSeedQueriesJan02 Xseed C.gaugeStep.L regionCutF bRegion
    (actualExplicitMasterAssignmentOperandLinksJan02 k ords labels)

def actualExplicitMasterAssignmentRawHeldPacketJan02(k:Key)(ords:List (ℕ×ℕ))
    (labels:List (ActualExplicitAbsoluteSlotLabelJan02
      (actualOldResolvedOpen432 N M WMaster).bank
      (actualOldResolvedPair432 N M WMaster).bank)):Packet:=
  {held:=actualRegionQueryHeldJan02
    (actualExplicitMasterAssignmentOperandSeedsJan02 k ords labels)}

local notation "MasterPriorWithOrbit" l I cs j a b d bs choices=>fun k:Key=>''')
once('''  let P:=actualOldCurrentReadPacketUnion432 P1
    (actualExplicitMasterRegionRawHeldPacketJan02 seedIso regionNameIso k
      (actualExplicitMasterRegionOrdinalsAtJan02 j k))
''','''  let P2:=actualOldCurrentReadPacketUnion432 P1
    (actualExplicitMasterRegionRawHeldPacketJan02 seedIso regionNameIso k
      (actualExplicitMasterRegionOrdinalsAtJan02 j k))
  let P:=actualOldCurrentReadPacketUnion432 P2
    (actualExplicitMasterAssignmentRawHeldPacketJan02 k
      (actualExplicitMasterRegionOrdinalsAtJan02 j k)
      (actualExplicitMasterOwnedAbsoluteLabelsJan02 j a b d bs k))
''')
once('''  exact owner∪currentC∪post∪prior∪window∪near
''','''  let assignmentQueries:=actualExplicitMasterAssignmentOperandSeedsJan02 k
    (actualExplicitGlobalOwnerTraceJan02 p k).regions (actualExplicitGlobalOwnerTraceJan02 p k).assignment
  exact owner∪currentC∪post∪prior∪window∪near∪assignmentQueries
''')
once('''  actualOldCurrentReadPacketUnion432
    (actualOldCurrentReadPacketUnion432
      (actualOldCurrentReadPacketUnion432 P {z:=globalBaseZSource k})
      (actualIntrinsicPriorQueryPacketJan02 (I:=Act) C.gaugeStep tr.maskQuery.1 tr.maskQuery.2))
    (actualExplicitMasterRegionRawHeldPacketJan02 seedIso regionNameIso k tr.regions)
''','''  actualOldCurrentReadPacketUnion432
    (actualOldCurrentReadPacketUnion432
      (actualOldCurrentReadPacketUnion432
        (actualOldCurrentReadPacketUnion432 P {z:=globalBaseZSource k})
        (actualIntrinsicPriorQueryPacketJan02 (I:=Act) C.gaugeStep tr.maskQuery.1 tr.maskQuery.2))
      (actualExplicitMasterRegionRawHeldPacketJan02 seedIso regionNameIso k tr.regions))
    (actualExplicitMasterAssignmentRawHeldPacketJan02 k tr.regions tr.assignment)
''')
P.write_text(s)
