import ActualCorrectedFiniteRegionWordsJan02

/-! Actual original empty rotation/ad/tail identity region
choice is present in the finite original generator for
every degree cap and every delta-hit roster, including
when all nonempty paths are absent. The physical owner
guard survives even on this empty identity word. This
does not imply an outside B has only H500 support or that
its complete graph is disjoint from a given local class. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
open scoped BigOperators Matrix
noncomputable section
variable {F Read:Type}[Fintype F][DecidableEq F][LinearOrder F]
variable (A:PathMatrix F F)
variable (bareHit:ActualOldSameBareQuadPath432 A→Bool)

theorem actualIntrinsicEmptyBareRegionPresentJan02(ad bare:ℕ):
    []∈actualBareRegionTermsThroughJan02 A bareHit ad bare:=by
  classical
  unfold actualBareRegionTermsThroughJan02 actualOrderedWordsThroughJan02
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨0,by simp,by simp [actualOrderedWordsExactJan02]⟩,?_⟩
  simp [actualRotationProjectedWord]

/-- Original exact empty dependent tuple is available and
unique, regardless of any choice lists on a vacuous domain. -/
theorem actualIntrinsicEmptyConjugationPresentJan02
    {m:ℕ}{T:Fin m→Type}(xs:∀i,List (T i))(h:m=0):
    ∃q:(∀i,T i),q∈actualFinWordChoicesJan02 xs:=by
  subst m
  exact ⟨fun i=>Fin.elim0 i,by simp [actualFinWordChoicesJan02]⟩

variable (R:ActualOldSelectedDuhamelRegion432 F Read)(J:Matrix F F ℂ)
variable (numberHit:ActualOldNumberQuadPath432 A→Bool)
variable (ad tail:ℕ)

/-- The literal original generator selects a real empty
rotation ordinal, the unique empty conjugation tuple and
the empty tail. No added identity coefficient choice. -/
theorem actualIntrinsicIdentityRegionChoicePresentJan02
    (i:Fin R.terms.length)(hi:R.terms.get i=[]):
    ∃p∈actualDressedRegionChoicesThroughJan02 A numberHit R J ad tail,
      p.rotationIndex=i∧p.numberTail=[]:=by
  classical
  have hLen:(actualOldRotationChosenReadWord432 R J i).term.2.length=0:=by
    simp [actualOldRotationChosenReadWord432,hi,actualOldSameBareDuhamelTerm432]
  obtain ⟨q,hq⟩:=actualIntrinsicEmptyConjugationPresentJan02
    (fun j:Fin (actualOldRotationChosenReadWord432 R J i).term.2.length=>
      actualNumberAdThroughJan02 A ((actualOldRotationChosenReadWord432 R J i).term.2.get j) ad) hLen
  refine ⟨⟨i,q,[]⟩,?_,rfl,rfl⟩
  unfold actualDressedRegionChoicesThroughJan02
  apply List.mem_flatMap.mpr
  refine ⟨i,by simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨q,hq,?_⟩
  apply List.mem_map.mpr
  refine ⟨[],?_,rfl⟩
  unfold actualOrderedWordsThroughJan02
  exact List.mem_flatMap.mpr ⟨0,by simp,by simp [actualOrderedWordsExactJan02]⟩

variable (A0:PathMatrix F F)(shape:∀i j,A.Path i j≃A0.Path i j)
variable (r1:ActualPathReadRegistry432 A Read)(r0:ActualPathReadRegistry432 A0 Read)

/-- Actual resulting identity coefficient is 1, its raw
letter list is empty, yet its guard list remains exactly
the actual original owner guard. The regional scalar I is
a separate original occurrence and not inserted here. -/
theorem actualIntrinsicIdentityRegionWordJan02
    (p:ActualOldDressedRegionChoice432 R J A)
    (hi:R.terms.get p.rotationIndex=[])(ht:p.numberTail=[]):
    let w:=actualOldDressedRegionWord432 shape r1 r0 R J p
    w.term=(1,[])∧w.reads=R.guardReads:=by
  classical
  have hLen:(actualOldRotationChosenReadWord432 R J p.rotationIndex).term.2.length=0:=by
    simp [actualOldRotationChosenReadWord432,hi,actualOldSameBareDuhamelTerm432]
  have hRaw:(actualOldRotationChosenReadWord432 R J p.rotationIndex).term=(1,[]):=by
    simp [actualOldRotationChosenReadWord432,hi,actualOldSameBareDuhamelTerm432,
      actualRotationProjectedWord,actualRotationSimplex]
  have hRead:(actualOldRotationChosenReadWord432 R J p.rotationIndex).reads=R.guardReads:=by
    simp [actualOldRotationChosenReadWord432,hi]
  haveI: IsEmpty (Fin (actualOldRotationChosenReadWord432 R J p.rotationIndex).term.2.length):=
    ⟨fun i=>Nat.not_lt_zero i.val (hLen ▸ i.isLt)⟩
  have hLetters:List.ofFn (fun i=>(p.conjugation i).1)=[]:=by
    apply List.length_eq_zero_iff.mp
    simp [hLen]
  have hConjReads:(List.ofFn (fun i=>actualOldNumberAdExpReads432 r1 (p.conjugation i).2)).flatten=[]:=by
    have hh:List.ofFn (fun i=>actualOldNumberAdExpReads432 r1 (p.conjugation i).2)=[]:=by
      apply List.length_eq_zero_iff.mp
      simp [hLen]
    simp [hh]
  simp [actualOldDressedRegionWord432,actualOldDuhamelReadWordJoin432,
    actualOldConjugatedRotationWord432,actualOldNumberDuhamelWord432,
    hRaw,hRead,hLetters,hConjReads,ht,actualRotationSimplex]

end
end Step17Source.Occupied.Marked
