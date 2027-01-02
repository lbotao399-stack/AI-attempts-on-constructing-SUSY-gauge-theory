import ActualCorrectedFiniteRegionWordsJan02

/-! Exact original finite generated degree bounds needed
for the static reference potential region carrier.
All statements are on actual original generator labels,
not arbitrary selected Duhamel terms. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
noncomputable section
variable {S Step A:Type}
theorem actualIntrinsicRoutesExactDegreeJan02
    (next:S→List (S×Step))(input:S)(n:ℕ)
    (r:ActualFiniteAdRouteJan02 S Step)
    (h:r∈actualFiniteAdRoutesExactJan02 next input n):r.degree=n:=by
  induction n generalizing r with
  | zero=>simp [actualFiniteAdRoutesExactJan02] at h
          subst r
          rfl
  | succ n ih=>
      obtain ⟨p,hp,hmem⟩:=List.mem_flatMap.mp h
      obtain ⟨q,_,rfl⟩:=List.mem_map.mp hmem
      simp [actualFiniteAdRoutePrependJan02,ih p hp]

theorem actualIntrinsicRoutesThroughDegreeJan02
    (next:S→List (S×Step))(input:S)(n:ℕ)
    (r:ActualFiniteAdRouteJan02 S Step)
    (h:r∈actualFiniteAdRoutesThroughJan02 next input n):r.degree≤n:=by
  obtain ⟨k,hk,hr⟩:=List.mem_flatMap.mp h
  rw [actualIntrinsicRoutesExactDegreeJan02 next input k r hr]
  exact Nat.lt_succ_iff.mp (List.mem_range.mp hk)

theorem actualIntrinsicOrderedWordsThroughLengthJan02
    (xs:List A)(n:ℕ)(w:List A)(h:w∈actualOrderedWordsThroughJan02 xs n):
    w.length≤n∧∀x∈w,x∈xs:=by
  obtain ⟨k,hk,hw⟩:=List.mem_flatMap.mp h
  obtain ⟨hl,hm⟩:=(actualOrderedWordsExactMemJan02 xs k w).mp hw
  exact ⟨hl ▸ Nat.lt_succ_iff.mp (List.mem_range.mp hk),hm⟩

/-- Every original actual dependent finite conjugation tuple
chooses its own entry from that original per-letter list. -/
theorem actualIntrinsicFinWordChoicesMemJan02
    {n:ℕ}{X:Fin n→Type}(xs:∀i,List (X i))(t:∀i,X i)
    (ht:t∈actualFinWordChoicesJan02 xs):∀i,t i∈xs i:=by
  induction n with
  | zero=>intro i;exact Fin.elim0 i
  | succ n ih=>
      obtain ⟨a,ha,ht'⟩:=List.mem_flatMap.mp ht
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp ht'
      intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · exact ha
      · exact ih (fun j:Fin n=>xs j.succ) w hw j

section Actual
variable {F Read:Type}[Fintype F][DecidableEq F][LinearOrder F]
variable (P:PathMatrix F F)
theorem actualIntrinsicBareAdDegreeJan02(input:SignedSlot F)(ad:ℕ)
    (p:SignedSlot F×ActualOldSameBareAdExpPath432 P)
    (h:p∈actualBareAdThroughJan02 P input ad):p.2.degree≤ad:=by
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp h
  exact actualIntrinsicRoutesThroughDegreeJan02 _ _ _ r hr

theorem actualIntrinsicNumberAdDegreeJan02(input:SignedSlot F)(ad:ℕ)
    (p:SignedSlot F×ActualOldNumberAdExpPath432 P)
    (h:p∈actualNumberAdThroughJan02 P input ad):p.2.degree≤ad:=by
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp h
  exact actualIntrinsicRoutesThroughDegreeJan02 _ _ _ r hr

variable (bareHit:ActualOldSameBareQuadPath432 P→Bool)
variable (numberHit:ActualOldNumberQuadPath432 P→Bool)

theorem actualIntrinsicBareDuhamelAdDegreesJan02(ad:ℕ)
    (p:ActualOldSameBareDuhamelPath432 P)
    (h:p∈actualBareDuhamelRosterJan02 P bareHit ad):
    p.adL.degree≤ad∧p.adR.degree≤ad:=by
  obtain ⟨q,hq,hp⟩:=List.mem_flatMap.mp h
  obtain ⟨l,hl,hp⟩:=List.mem_flatMap.mp hp
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hp
  exact ⟨actualIntrinsicBareAdDegreeJan02 P _ ad l hl,
    actualIntrinsicBareAdDegreeJan02 P _ ad r hr⟩

theorem actualIntrinsicNumberDuhamelAdDegreesJan02(ad:ℕ)
    (p:ActualOldNumberDuhamelPath432 P)
    (h:p∈actualNumberDuhamelRosterJan02 P numberHit ad):
    p.adL.degree≤ad∧p.adR.degree≤ad:=by
  obtain ⟨q,hq,hp⟩:=List.mem_flatMap.mp h
  obtain ⟨l,hl,hp⟩:=List.mem_flatMap.mp hp
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hp
  exact ⟨actualIntrinsicNumberAdDegreeJan02 P _ ad l hl,
    actualIntrinsicNumberAdDegreeJan02 P _ ad r hr⟩

theorem actualIntrinsicBareRegionDegreeJan02(ad bare:ℕ)
    (w:List (ActualOldSameBareDuhamelPath432 P))
    (h:w∈actualBareRegionTermsThroughJan02 P bareHit ad bare):
    w.length≤bare∧∀p∈w,p.adL.degree≤ad∧p.adR.degree≤ad:=by
  have hw:=actualIntrinsicOrderedWordsThroughLengthJan02 _ _ w (List.mem_filter.mp h).1
  exact ⟨hw.1,fun p hp=>actualIntrinsicBareDuhamelAdDegreesJan02 P bareHit ad p (hw.2 p hp)⟩

variable (R:ActualOldSelectedDuhamelRegion432 F Read)(J:Matrix F F ℂ)
theorem actualIntrinsicDressedRegionDegreeJan02(ad tail:ℕ)
    (p:ActualOldDressedRegionChoice432 R J P)
    (h:p∈actualDressedRegionChoicesThroughJan02 P numberHit R J ad tail):
    (∀i,(p.conjugation i).2.degree≤ad)∧
      p.numberTail.length≤tail∧∀s∈p.numberTail,s.adL.degree≤ad∧s.adR.degree≤ad:=by
  obtain ⟨i,_,h⟩:=List.mem_flatMap.mp h
  obtain ⟨q,hq,h⟩:=List.mem_flatMap.mp h
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp h
  have ht':=actualIntrinsicOrderedWordsThroughLengthJan02 _ _ t ht
  exact ⟨fun j=>actualIntrinsicNumberAdDegreeJan02 P _ ad (q j)
      (actualIntrinsicFinWordChoicesMemJan02 _ q hq j),
    ht'.1,fun p hp=>actualIntrinsicNumberDuhamelAdDegreesJan02 P numberHit ad p (ht'.2 p hp)⟩
end Actual
end
end Step17Source.Occupied.Marked
