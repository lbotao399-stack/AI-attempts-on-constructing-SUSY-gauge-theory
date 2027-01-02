import ActualExplicitOriginalRegionOrdinalJan02
import ActualStrictPickedRegionOrdinalJan02

/-! Literal original paired ordinal/pick bridge. The original
numbered selected word carries its actual chosen region
word/read and all raw signed letters; no numerical equality
of words or surviving-slot filter determines a region owner.
Source-only native adoption of strict finite recurrence. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {F Read Chart Region:Type}[Fintype F][DecidableEq F][LinearOrder F]
local notation "PW"=>ActualOldPricedNumberedWord432 F Read Chart

theorem actualExplicitStrictOrdinalRecurrenceEqJan02(z0:Chart)(rs:List (List PW)):
    ActualStrictPickedRegionOrdinalJan02.ordRows
      (fun t q=>actualOldPricedWordJoin432 t q z0) actualExplicitOrdinalUnitJan02 rs=
      actualExplicitOriginalOrdinalRowsJan02 z0 rs:=by
  induction rs with
  | nil=>rfl
  | cons xs rs ih=>
    simp only [ActualStrictPickedRegionOrdinalJan02.ordRows,actualExplicitOriginalOrdinalRowsJan02,
      ActualExplicitStrictRegionalOrdinalsJan02.ordinalRows,
      ActualStrictPickedRegionOrdinalJan02.entries,ActualExplicitStrictRegionalOrdinalsJan02.entries]
    rw [ih]

theorem actualExplicitNativePickedRecurrenceEqJan02(z0:Chart)
    (rs:List (Region×List PW)):
    (actualOldPickedRegionReadWordExpansion432 z0 rs).map (fun w=>(w.picked,w.value))=
      ActualStrictPickedRegionOrdinalJan02.pickedRows
        (fun t q=>actualOldPricedWordJoin432 t q z0) actualExplicitOrdinalUnitJan02 rs:=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    rcases r with ⟨r,xs⟩
    simp only [actualOldPickedRegionReadWordExpansion432,
      ActualStrictPickedRegionOrdinalJan02.pickedRows,List.map_flatMap,List.map_map]
    rw [←ih]
    simp only [List.map_map]
    rfl

/-- Original owned raw letters and actual picked region words
are projections of precisely the same original recurrence,
so the whole raw signed word is the concatenation of the
chosen region raw letters, including later CAR-deleted ones. -/
theorem actualExplicitNativeOwnedPickedProjectionJan02(z0:Chart)
    (rs:List (Region×List PW)):
    (actualOldOwnedPricedDuhamelExpansion432 z0 rs).map (fun w=>(w.value,w.letters))=
    (actualOldPickedRegionReadWordExpansion432 z0 rs).map
      (fun w=>(w.value,w.picked.flatMap (fun r=>r.2.raw.map (fun a=>(r.1,a))))):=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    rcases r with ⟨r,xs⟩
    simp only [actualOldOwnedPricedDuhamelExpansion432,actualOldPickedRegionReadWordExpansion432,
      List.map_flatMap,List.map_map]
    congr 1
    funext t
    let f:=fun w:PW×List (Region×SignedSlot F)=>
      (actualOldPricedWordJoin432 t w.1 z0,t.raw.map (fun a=>(r,a))++w.2)
    have h:=congrArg (List.map f) ih
    simpa [f,List.map_map,Function.comp_def,actualOldOwnedPricedWordJoin432,
      actualOldOwnedPricedWord432,actualOldPickedRegionReadWordJoin432] using h

/-- Position receipt: the ordinal/picked recursion determines the
literal actual region word at every positional index. No inverse
from numerical values, no equality test on the chosen word. -/
theorem actualExplicitPickedAtOrdinalJan02 {rs:List (Region×List PW)}
    {is:List ℕ}{ps:List (Region×PW)}
    (h:ActualStrictPickedRegionOrdinalJan02.validPicks rs is ps):
    ∀ k:ℕ, (do
      let i←is[k]?
      let row←rs[k]?
      let w←row.2[i]?
      pure (row.1,w))=ps[k]? :=by
  induction rs generalizing is ps with
  | nil=>
    cases is <;> cases ps <;> simp_all [ActualStrictPickedRegionOrdinalJan02.validPicks]
  | cons row rs ih=>
    cases is with
    | nil=>simp [ActualStrictPickedRegionOrdinalJan02.validPicks] at h
    | cons i is=>
      cases ps with
      | nil=>simp [ActualStrictPickedRegionOrdinalJan02.validPicks] at h
      | cons p ps=>
        rcases row with ⟨r,ws⟩
        rcases p with ⟨s,w⟩
        obtain ⟨hrs,hi,ht⟩:=h
        subst s
        intro k
        cases k with
        | zero=>simp [hi]
        | succ k=>simpa using ih ht k

/-- The picked list has exactly the original region-name list
and length, even for zero-letter words, not a surviving-slot
subset. This follows directly from the strict paired relation. -/
theorem actualExplicitPickedNamesJan02 {rs:List (Region×List PW)}
    {is:List ℕ}{ps:List (Region×PW)}
    (h:ActualStrictPickedRegionOrdinalJan02.validPicks rs is ps):
    ps.map Prod.fst=rs.map Prod.fst:=by
  induction rs generalizing is ps with
  | nil=>cases is <;> cases ps <;> simp_all [ActualStrictPickedRegionOrdinalJan02.validPicks]
  | cons row rs ih=>
    cases is with
    | nil=>simp [ActualStrictPickedRegionOrdinalJan02.validPicks] at h
    | cons i is=>
      cases ps with
      | nil=>simp [ActualStrictPickedRegionOrdinalJan02.validPicks] at h
      | cons p ps=>
        rcases row with ⟨r,ws⟩
        rcases p with ⟨s,w⟩
        obtain ⟨hrs,_,ht⟩:=h
        subst s
        simp [ih ht]

/-- The original region key selects precisely one literal picked
word when the actual declared names are distinct. -/
theorem actualExplicitPickedRegionSingletonJan02 [DecidableEq Region]
    (ps:List (Region×PW))(hn:(ps.map Prod.fst).Nodup)(p:Region×PW)(hp:p∈ps):
    ps.filter (fun q=>q.1=p.1)=[p]:=by
  induction ps with
  | nil=>simp at hp
  | cons a ps ih=>
    have hnot:= (List.nodup_cons.mp (show (a.1::ps.map Prod.fst).Nodup from hn)).1
    have htail:= (List.nodup_cons.mp (show (a.1::ps.map Prod.fst).Nodup from hn)).2
    rcases List.mem_cons.mp hp with rfl|hp
    · have hzero:ps.filter (fun q=>q.1=a.1)=[]:=by
        apply List.filter_eq_nil.mpr
        intro q hq
        have hnq:q.1≠a.1:=fun he=>hnot (he ▸ List.mem_map.mpr ⟨q,hq,rfl⟩)
        simp [hnq]
      simp [hzero]
    · have hne:a.1≠p.1:=fun he=>hnot (he.symm ▸ List.mem_map.mpr ⟨p,hp,rfl⟩)
      simp [hne,ih htail hp]

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "R0"=>OldPhysicalRead (N:=N)(M:=M)
variable [LinearOrder (Slot N.val)][DecidableEq Region]
variable (z0:Chart)
variable (regions:List (Region×List (ActualOldPricedNumberedWord432 (Slot N.val) R0 Chart)))
local notation "Lw"=>actualOldDressedCommonChartWords432 (N:=N)(M:=M) z0 (regions.map Prod.snd)

/-- Exact common original selected finite ordinal/picked row.
Strict generic paired recurrence was replayed; this source
adopts it into the literal old selected chronological Lw. -/
theorem actualExplicitOriginalOrdinalPickedValidJan02(i:Fin Lw.count):
    ActualStrictPickedRegionOrdinalJan02.validPicks regions.reverse
      (actualExplicitOriginalOrdinalAtJan02 z0 regions i).1
      (actualOldPickedRegionReadWordAt432 z0 regions i).picked:=by
  let jn:=fun t q=>actualOldPricedWordJoin432 t q z0
  let B:=ActualStrictPickedRegionOrdinalJan02.bothRows jn actualExplicitOrdinalUnitJan02 regions.reverse
  have hB:B.length=Lw.count:=by
    rw [ActualStrictPickedRegionOrdinalJan02.ordinalLength,
      actualExplicitStrictOrdinalRecurrenceEqJan02,←List.map_reverse,
      actualExplicitOriginalOrdinalLengthJan02]
  let k:Fin B.length:=Fin.cast hB.symm i
  have hv:=ActualStrictPickedRegionOrdinalJan02.commonIndexValid jn actualExplicitOrdinalUnitJan02
    regions.reverse k
  unfold actualExplicitOriginalOrdinalAtJan02 actualOldPickedRegionReadWordAt432
  rw [←actualExplicitNativePickedRecurrenceEqJan02]
  simpa [jn,B,k,actualExplicitStrictOrdinalRecurrenceEqJan02,List.get_map] using hv

theorem actualExplicitOriginalOwnedLettersFromPickedJan02(i:Fin Lw.count):
    (actualOldComparisonOwnedRosterAt432 z0 regions i).letters=
    (actualOldPickedRegionReadWordAt432 z0 regions i).picked.flatMap
      (fun r=>r.2.raw.map (fun a=>(r.1,a))) :=by
  have h:=actualExplicitNativeOwnedPickedProjectionJan02 z0 regions.reverse
  have hh:=congrArg (fun xs:List (_×List (Region×SignedSlot (Slot N.val)))=>xs[i.val]?) h
  have ho:i.val<(actualOldOwnedPricedDuhamelExpansion432 z0 regions.reverse).length:=
    (actualOldComparisonOwnedRosterLength432 z0 regions).symm ▸ i.isLt
  have hp:i.val<(actualOldPickedRegionReadWordExpansion432 z0 regions.reverse).length:=
    (actualOldPickedRegionReadWordLength432 z0 regions).symm ▸ i.isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem ho,
    List.getElem?_eq_getElem hp,Option.map_some,Option.some.injEq] at hh
  exact congrArg Prod.snd hh

end Step17Source.Occupied.Marked
