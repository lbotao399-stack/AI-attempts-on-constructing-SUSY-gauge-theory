import ActualExplicitRegionalShapeSquareJan02
import ActualExplicitFixedSymmetricRegionJan02
import B7ActualOldComparisonPickedRegionReadRoster432

/-! Literal fixed selected newest/older region path read transport.
Compare only the same stage's filled fields; use the four actual
shape corners to transport the older label selected from the
fixed newest base. Source-only pending the original native imports. -/
noncomputable section
namespace Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open XuGap.ActualFiniteSU2OverlapU01
open ActualCountablePathReadAgreement432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
variable {N M:ℕ+}{Read Key I Chart:Type}{q:ℕ}
  [Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "FS"=>Slot N.val
variable [LinearOrder FS]
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)
local notation "C"=>T.common
variable (Fσ Vstar:Chart→Paper.GaugeField N)(z0:Chart)
variable (regionOf:ActualMidStoredLink432 N→Option (Fin q))
variable (readF readVs query:(Paper.Lattice N×Fin 4)→List Read)
variable (j:Fin q)
local notation "U" z stage=>actualHybridMidField432 (Fσ z) (Vstar z) regionOf stage
local notation "r" stage=>actualOldHybridSignReadMap432 readF readVs query regionOf stage
local notation "f"=>actualCenteredFineCut N C.spinStep.L C.cutF
local notation "k"=>j.val+1
local notation "slot"=>actualOldCenteredFineSlotEquiv432 N C.spinStep.L C.cutF
local notation "SIGN" z stage =>
  actualOldHistorySymLiteralCumulativeHybridSignBank432 C.spinHs C.spinStep C.cutF
    (Fσ z) (Vstar z) regionOf stage readF readVs query C.η C.K C.a
local notation "GRAPH" z stage=>
  explicitHybridGraph T prior Fσ Vstar regionOf readF readVs query z stage
local notation "sIso" z w stage older=>
  actualOldHistorySymLiteralCumulativeSignIso432 C.spinHs (U z stage) (U w older)
    f C.η C.K C.a (r stage) (r older) 1
local notation "gIso" z w stage older=>
  explicitHybridGraphIso T prior Fσ Vstar regionOf readF readVs query z w stage older
local notation "sAnchor" z i l=>
  ((sIso z0 z0 k k).shape i l).symm.trans ((sIso z0 z k k).shape i l)
local notation "gAnchor" z i l=>
  ((gIso z0 z0 k k).shape i l).symm.trans ((gIso z0 z k k).shape i l)

/-- Exact native hybrid map includes one of the actual field read
lists, besides immutable original query. Every stored link has
a literal read in either field decoder in the direct physical
compiler. No requirement that the two lists coincide. -/
theorem actualHybridReads_nonemptyJan02 (stage:ℕ)
    (hF:∀e,readF e≠[])(hV:∀e,readVs e≠[])
    (e:Paper.Lattice N×Fin 4):(r stage) e≠[]:=by
  unfold actualOldHybridSignReadMap432
  cases h:regionOf e with
  | none=>simp [h,hF e]
  | some i=>by_cases hi:i.val<stage <;> simp [h,hi,hF e,hV e]

variable (hF:∀e,readF e≠[])(hV:∀e,readVs e≠[])
local notation "hr" stage=>fun e h=>False.elim (by
  have hn:=actualHybridReads_nonemptyJan02 regionOf readF readVs query stage hF hV e
  cases he:(r stage) e with
  | nil=>exact hn he
  | cons b bs=>exact h b (by simp [he]))

local notation "sRead" z w stage=>
  actualExplicitRegionalSignReadJan02 C.spinHs f C.η C.K C.a 1
    (U z stage) (U w stage) (r stage) (agree:=fun _=>False) (hr stage)
local notation "gRead" z w stage=>
  actualExplicitRegionalGraphReadJan02 C.spinHs f C.η C.K C.a 1 prior C.spinStep
    (U z stage) (U w stage) (r stage) (agree:=fun _=>False) (hr stage)

theorem actualRegionSignSameStageReadsJan02 (z w:Chart)(stage:ℕ)(i l:SpinSite N)
    (p:(SIGN z stage).Path i l):
    (SIGN z stage).reads i l p=
      (SIGN w stage).reads i l ((sIso z w stage stage).shape i l p):=by
  have hi:=actualExplicitRegionalSignReadShapeJan02 C.spinHs f C.η C.K C.a 1
    (U z stage) (U w stage) (r stage) (agree:=fun _=>False) (hr stage)
  have h:=(sRead z w stage).sameReads i l p
  change _=(SIGN w stage).reads i l ((sRead z w stage).liftIso.shape i l p) at h
  rwa [hi] at h

theorem actualRegionGraphSameStageReadsJan02 (z w:Chart)(stage:ℕ)(i l:SpinSite N)
    (p:(GRAPH z stage).Path i l):
    (GRAPH z stage).reads i l p=
      (GRAPH w stage).reads i l ((gIso z w stage stage).shape i l p):=by
  have hi:=actualExplicitRegionalGraphReadIsoJan02 C.spinHs f C.η C.K C.a 1 prior C.spinStep
    (U z stage) (U w stage) (r stage) (agree:=fun _=>False) (hr stage)
  have h:=(gRead z w stage).sameReads i l p
  change _=(GRAPH w stage).reads i l ((gRead z w stage).liftIso.shape i l p) at h
  rw [hi] at h
  exact h

/-- The self-base map need not be definitionally identity.
Its inverse preserves exactly the same read list. -/
theorem actualRegionSignNewestAnchorReadsJan02 (z:Chart)(i l:SpinSite N)(p:(SIGN z0 k).Path i l):
    (SIGN z k).reads i l (sAnchor z i l p)=(SIGN z0 k).reads i l p:=by
  let p' := ((sIso z0 z0 k k).shape i l).symm p
  have h0:=actualRegionSignSameStageReadsJan02 T Fσ Vstar regionOf readF readVs query
    hF hV z0 z0 k i l p'
  have hz:=actualRegionSignSameStageReadsJan02 T Fσ Vstar regionOf readF readVs query
    hF hV z0 z k i l p'
  simpa [p'] using hz.symm.trans h0

theorem actualRegionGraphNewestAnchorReadsJan02 (z:Chart)(i l:SpinSite N)(p:(GRAPH z0 k).Path i l):
    (GRAPH z k).reads i l (gAnchor z i l p)=(GRAPH z0 k).reads i l p:=by
  let p' := ((gIso z0 z0 k k).shape i l).symm p
  have h0:=actualRegionGraphSameStageReadsJan02 T prior Fσ Vstar regionOf readF readVs query
    hF hV z0 z0 k i l p'
  have hz:=actualRegionGraphSameStageReadsJan02 T prior Fσ Vstar regionOf readF readVs query
    hF hV z0 z k i l p'
  simpa [p'] using hz.symm.trans h0

/-- Compare older reads only at the older stage. The genuine
newest→older shape square retains the originally selected path. -/
theorem actualRegionSignOlderAnchorReadsJan02 (z:Chart)(i l:SpinSite N)(p:(SIGN z0 k).Path i l):
    (SIGN z j.val).reads i l
      ((sIso z z k j.val).shape i l (sAnchor z i l p))=
    (SIGN z0 j.val).reads i l ((sIso z0 z0 k j.val).shape i l p):=by
  let p' := ((sIso z0 z0 k k).shape i l).symm p
  have sqz:=actualExplicitCumulativeSignRegionalSquareJan02 C.spinHs
    (U z0 k) (U z k) (U z0 j.val) (U z j.val) f C.η C.K C.a
    (r k) (r k) (r j.val) (r j.val) 1 i l p'
  have sq0:=actualExplicitCumulativeSignRegionalSquareJan02 C.spinHs
    (U z0 k) (U z0 k) (U z0 j.val) (U z0 j.val) f C.η C.K C.a
    (r k) (r k) (r j.val) (r j.val) 1 i l p'
  have h0:=actualRegionSignSameStageReadsJan02 T Fσ Vstar regionOf readF readVs query
    hF hV z0 z0 j.val i l ((sIso z0 z0 k j.val).shape i l p')
  have hz:=actualRegionSignSameStageReadsJan02 T Fσ Vstar regionOf readF readVs query
    hF hV z0 z j.val i l ((sIso z0 z0 k j.val).shape i l p')
  change _=(SIGN z0 j.val).reads i l _ at h0
  rw [sqz] at hz
  rw [sq0] at h0
  simpa [p'] using hz.symm.trans h0

theorem actualRegionGraphOlderAnchorReadsJan02 (z:Chart)(i l:SpinSite N)(p:(GRAPH z0 k).Path i l):
    (GRAPH z j.val).reads i l
      ((gIso z z k j.val).shape i l (gAnchor z i l p))=
    (GRAPH z0 j.val).reads i l ((gIso z0 z0 k j.val).shape i l p):=by
  let p':=((gIso z0 z0 k k).shape i l).symm p
  have sqz:=actualExplicitGraphRegionalSquareJan02 C.spinHs
    (U z0 k) (U z k) (U z0 j.val) (U z j.val) f C.η C.K C.a
    (r k) (r k) (r j.val) (r j.val) 1 prior C.spinStep i l p'
  have sq0:=actualExplicitGraphRegionalSquareJan02 C.spinHs
    (U z0 k) (U z0 k) (U z0 j.val) (U z0 j.val) f C.η C.K C.a
    (r k) (r k) (r j.val) (r j.val) 1 prior C.spinStep i l p'
  have h0:=actualRegionGraphSameStageReadsJan02 T prior Fσ Vstar regionOf readF readVs query
    hF hV z0 z0 j.val i l ((gIso z0 z0 k j.val).shape i l p')
  have hz:=actualRegionGraphSameStageReadsJan02 T prior Fσ Vstar regionOf readF readVs query
    hF hV z0 z j.val i l ((gIso z0 z0 k j.val).shape i l p')
  rw [sqz] at hz
  rw [sq0] at h0
  simpa [p'] using hz.symm.trans h0

/-- The native resolved color path retains exactly the fixed
base subtype p.1 and pulls the coefficient/read at the
same physical endpoint slots. No new keep on current values. -/
variable (keepS:∀i l,Finset ((SIGN z0 k).Path i l))
variable (keepG:∀i l,Finset ((GRAPH z0 k).Path i l))
local notation "S1" z=>fixedNewestSign T Fσ Vstar z0 regionOf readF readVs query j keepS z
local notation "S0" z=>fixedOlderSign T Fσ Vstar z0 regionOf readF readVs query j keepS z
local notation "G1" z=>fixedNewestGraph T prior Fσ Vstar z0 regionOf readF readVs query j keepG z
local notation "G0" z=>fixedOlderGraph T prior Fσ Vstar z0 regionOf readF readVs query j keepG z

theorem actualFixedNewestSignReadsJan02(z:Chart)(i l:FS)(p:(S1 z0).bank.Path i l):
    (S1 z).reads i l p=(S1 z0).reads i l p:=by
  change (SIGN z k).reads (slot i).1 (slot l).1
    (sAnchor z (slot i).1 (slot l).1 p.1)=
    (SIGN z0 k).reads (slot i).1 (slot l).1
    (sAnchor z0 (slot i).1 (slot l).1 p.1)
  rw [actualRegionSignNewestAnchorReadsJan02 T Fσ Vstar z0 regionOf readF readVs query j hF hV,
    actualRegionSignNewestAnchorReadsJan02 T Fσ Vstar z0 regionOf readF readVs query j hF hV]

theorem actualFixedOlderSignReadsJan02(z:Chart)(i l:FS)(p:(S1 z0).bank.Path i l):
    (S0 z).reads i l p=(S0 z0).reads i l p:=by
  change (SIGN z j.val).reads (slot i).1 (slot l).1
    ((sIso z z k j.val).shape (slot i).1 (slot l).1 (sAnchor z (slot i).1 (slot l).1 p.1))=
    (SIGN z0 j.val).reads (slot i).1 (slot l).1
    ((sIso z0 z0 k j.val).shape (slot i).1 (slot l).1 (sAnchor z0 (slot i).1 (slot l).1 p.1))
  rw [actualRegionSignOlderAnchorReadsJan02 T Fσ Vstar z0 regionOf readF readVs query j hF hV,
    actualRegionSignOlderAnchorReadsJan02 T Fσ Vstar z0 regionOf readF readVs query j hF hV]

theorem actualFixedNewestGraphReadsJan02(z:Chart)(i l:FS)(p:(G1 z0).bank.Path i l):
    (G1 z).reads i l p=(G1 z0).reads i l p:=by
  change (GRAPH z k).reads (slot i).1 (slot l).1
    (gAnchor z (slot i).1 (slot l).1 p.1)=
    (GRAPH z0 k).reads (slot i).1 (slot l).1
    (gAnchor z0 (slot i).1 (slot l).1 p.1)
  rw [actualRegionGraphNewestAnchorReadsJan02 T prior Fσ Vstar z0 regionOf readF readVs query j hF hV,
    actualRegionGraphNewestAnchorReadsJan02 T prior Fσ Vstar z0 regionOf readF readVs query j hF hV]

theorem actualFixedOlderGraphReadsJan02(z:Chart)(i l:FS)(p:(G1 z0).bank.Path i l):
    (G0 z).reads i l p=(G0 z0).reads i l p:=by
  change (GRAPH z j.val).reads (slot i).1 (slot l).1
    ((gIso z z k j.val).shape (slot i).1 (slot l).1 (gAnchor z (slot i).1 (slot l).1 p.1))=
    (GRAPH z0 j.val).reads (slot i).1 (slot l).1
    ((gIso z0 z0 k j.val).shape (slot i).1 (slot l).1 (gAnchor z0 (slot i).1 (slot l).1 p.1))
  rw [actualRegionGraphOlderAnchorReadsJan02 T prior Fσ Vstar z0 regionOf readF readVs query j hF hV,
    actualRegionGraphOlderAnchorReadsJan02 T prior Fσ Vstar z0 regionOf readF readVs query j hF hV]

variable (terms:List (List (ActualOldSameBareDuhamelPath432 (S1 z0).bank)))
variable (guard:List Read)
local notation "RR" z=>fixedSignRegion T Fσ Vstar z0 regionOf readF readVs query j keepS terms guard z
variable (choice:ActualOldDressedRegionChoice432 (RR z0) (liftSpin spinJ) (G1 z0).bank)
local notation "word" z=>fixedDressedWord T prior Fσ Vstar z0 regionOf readF readVs query j
  keepS keepG terms guard choice z

/-- Every actual word read is the ordered append of the chosen
rotation's newest/older delta/ad reads, its full guard, the
number ad chains and the number tail's newest/older reads.
The chosen base indices and raw slots are fixed, including
the dependent amount of conjugation. -/
theorem actualFixedDressedWordReadsJan02 (z:Chart):
    (word z).reads=(word z0).reads:=by
  have hs1:=actualFixedNewestSignReadsJan02 T Fσ Vstar z0 regionOf readF readVs query j hF hV keepS z
  have hs0:=actualFixedOlderSignReadsJan02 T Fσ Vstar z0 regionOf readF readVs query j hF hV keepS z
  have hg1:=actualFixedNewestGraphReadsJan02 T prior Fσ Vstar z0 regionOf readF readVs query j hF hV keepG z
  have hg0:=actualFixedOlderGraphReadsJan02 T prior Fσ Vstar z0 regionOf readF readVs query j hF hV keepG z
  simp [fixedDressedWord,actualOldDressedRegionWord432,actualOldDuhamelReadWordJoin432,
    actualOldConjugatedRotationWord432,actualOldRotationChosenReadWord432,
    actualOldNumberDuhamelWord432,actualOldNumberDuhamelReads432,
    actualOldNumberAdExpReads432,actualOldNumberQuadReads432,
    actualOldSameBareDuhamelReads432,actualOldSameBareAdExpReads432,
    actualOldSameBareQuadReads432,fixedDressedChoice,fixedSignRegion,
    pullBareDuhamel,pullBareAd,pullBareAdStep,pullBareQuad,
    pullNumberDuhamel,pullNumberAd,pullNumberStep,pullNumberQuad,actualOldNumberQuadPull432,
    actualOldSameBareQuadRelabel432,hs1,hs0,hg1,hg0]

/-- Same actual ordered raw letters for the fixed region
choice. The conjugated word carries precisely its chosen
output slot sequence and the number tail carries the fixed
(outL,outR) pairs, independently of all matrix coefficients.
This is separate from the already proved complete read equality. -/
theorem actualFixedDressedWordRawJan02(z:Chart):
    (word z).term.2=(word z0).term.2:=by
  simp [fixedDressedWord,actualOldDressedRegionWord432,actualOldDuhamelReadWordJoin432,
    actualComparisonTermJoin432,actualOldConjugatedRotationWord432,actualOldNumberDuhamelWord432,
    fixedDressedChoice,fixedSignRegion,pullBareDuhamelRaw,pullNumberDuhamel,
    pullNumberAd,pullNumberStep,pullNumberQuad]

/-- Every selected numbered region word in the actual fixed
source is read-stable, including words with no surviving raw
letters. No numerical selected-term filter. -/
theorem actualFixedSelectedRegionWordReadsJan02
    (d:ActualExplicitFixedSymRegionSelectionsJan02 T prior Fσ Vstar z0 regionOf readF readVs query j)
    (t:ActualOldPricedNumberedWord432 FS Read Chart)
    (ht:t∈actualExplicitFixedSymmetricSelectedRegionWords T prior Fσ Vstar z0 regionOf readF readVs query j d)
    (z:Chart):(t.word z).reads=(t.word z0).reads:=by
  obtain ⟨c,hc,rfl⟩:=List.mem_map.mp ht
  exact actualFixedDressedWordReadsJan02 T prior Fσ Vstar z0 regionOf readF readVs query j hF hV
    d.sKeep d.gKeep d.terms d.guard c.choice z

section ProductRead
variable {Region:Type}[DecidableEq Region]
variable (regions:List (Region×List (ActualOldPricedNumberedWord432 FS Read Chart)))

/-- A picked occurrence really belongs to one original region list.
The original reverse/cartesian expansion preserves repeated words
as separate list positions; this proof uses membership only to
obtain that occurrence's read identity, never to deduplicate it. -/
theorem actualPickedReadMembershipJan02
    (rs:List (Region×List (ActualOldPricedNumberedWord432 FS Read Chart)))
    (w:ActualOldPickedRegionReadWord432 FS Read Chart Region)
    (hw:w∈actualOldPickedRegionReadWordExpansion432 z0 rs)
    (t:Region×ActualOldPricedNumberedWord432 FS Read Chart)(ht:t∈w.picked):
    ∃ u∈rs,u.1=t.1 ∧ t.2∈u.2:=by
  induction rs generalizing w with
  | nil=>
    simp [actualOldPickedRegionReadWordExpansion432] at hw
    subst w
    simp at ht
  | cons u rs ih=>
    rcases u with ⟨r,us⟩
    simp only [actualOldPickedRegionReadWordExpansion432,List.mem_flatMap,List.mem_map] at hw
    obtain ⟨v,hv,p,hp,rfl⟩:=hw
    simp only [actualOldPickedRegionReadWordJoin432,List.mem_cons] at ht
    rcases ht with ht|ht
    · subst t
      exact ⟨(r,us),by simp,rfl,hv⟩
    · obtain ⟨u,hu,he,hm⟩:=ih p hp ht
      exact ⟨u,by simp [hu],he,hm⟩

/-- The exact picked region reads, not a new product of
separately exteriorized words, agree for all held chart
values once the actual constituent words are transported. -/
theorem actualFixedComparisonReadFromWordsJan02
    (rs:List (Region×List (ActualOldPricedNumberedWord432 FS (OldPhysicalRead (N:=N)(M:=M)) Chart)))
    (h:∀r∈rs,∀t∈r.2,∀z,(t.word z).reads=(t.word z0).reads)
    (i:Fin (actualOldDressedCommonChartWords432 (N:=N)(M:=M) z0
      (rs.map Prod.snd)).count)(r:Region)(z:Chart):
    actualOldSelectedComparisonRegionReads432 z0 rs i r z=
      actualOldSelectedComparisonRegionReads432 z0 rs i r z0:=by
  unfold actualOldSelectedComparisonRegionReads432
  apply List.flatMap_congr_left
  intro t ht
  have hm:=List.mem_of_mem_filter ht
  obtain ⟨u,hu,_,ht'⟩:=actualPickedReadMembershipJan02 z0 rs.reverse
    (actualOldPickedRegionReadWordAt432 z0 rs i) (List.get_mem _) t hm
  exact h u (List.mem_reverse.mp hu) t.2 ht' z
end ProductRead

end Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
