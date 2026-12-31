import ActualPermittedCompoundForest432

/-! Exact generated physical tree edges equal fixed hard internal
tree edges plus designated SECOND fine links of actual chosen
MID tree. Both inclusions concern literal stored positive link
rosters, not numerical path equality or support coalescence. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable (N:ℕ+)

theorem actualPermittedReadListAppend432 {K:ℕ+}
    (x:Paper.Lattice K)(p q:List Step):
    actualOccupiedPaperReadList x (p++q)=actualOccupiedPaperReadList x p++
      actualOccupiedPaperReadList (actualOccupiedPaperRouteEnd x p) q:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp [actualOccupiedPaperReadList,actualOccupiedPaperRouteEnd,ih]

def actualFixedHardCellTreeLinks432 (tag:ActualFixedHardTreeTag432 N)(m:Paper.Lattice N):
    Finset (FineLink N):=
  Finset.univ.biUnion (fun ε:ActualHardCellBits432=>
    (actualOccupiedPaperReadList (Paper.fineSite m) (actualHardLocalRoute432 N tag m ε)).toFinset)

def actualFixedHardTreeLinks432 (tag:ActualFixedHardTreeTag432 N):Finset (FineLink N):=
  Finset.univ.biUnion (actualFixedHardCellTreeLinks432 N tag)

theorem actualFixedHardFirstLinkMem432 (tag:ActualFixedHardTreeTag432 N)(m:Paper.Lattice N)(i:Fin 4):
    firstLink N (m,i)∈actualFixedHardCellTreeLinks432 N tag m:=by
  apply Finset.mem_biUnion.mpr
  refine ⟨actualHardCellSingleBit432 i,Finset.mem_univ _,?_⟩
  rw [actualHardLocalRouteSingle432]
  simp [actualOccupiedPaperReadList,actualOccupiedPaperPositiveRead,firstLink]

/-- Any route in the re-rooted internal tree uses only previously
fixed local edges. Both positive and reverse first-half reads
refer to the very same stored link. -/
theorem actualHardEntryReadsInFixed432
    (tag:ActualFixedHardTreeTag432 N)(m:Paper.Lattice N)
    (entry:Option (Fin 4))(ε:ActualHardCellBits432)(e:FineLink N)
    (he:e∈actualOccupiedPaperReadList (actualHardCellEncode432 N m (actualHardEntryBits432 entry))
      (actualHardEntryRoute432 N tag m entry ε)):
    e∈actualFixedHardCellTreeLinks432 N tag m:=by
  cases entry with
  | none=>
    exact Finset.mem_biUnion.mpr ⟨ε,Finset.mem_univ _,List.mem_toFinset.mpr
      (by simpa [actualHardEntryBits432,actualHardEntryRoute432,actualHardCellEncodeZero432] using he)⟩
  | some i=>
    let q:=actualHardLocalRoute432 N tag m ε
    rw [show actualHardEntryBits432 (some i)=actualHardCellSingleBit432 i from rfl,
      actualHardCellEncodeSingle432] at he
    by_cases h:q.head?=some (.inl i)
    · have hq:q=.inl i::q.tail:=by cases he:q <;> simp_all
      have hroute:actualHardEntryRoute432 N tag m (some i) ε=q.tail:=by
        simp [actualHardEntryRoute432,q,h]
      rw [hroute] at he
      apply Finset.mem_biUnion.mpr
      refine ⟨ε,Finset.mem_univ _,List.mem_toFinset.mpr ?_⟩
      change e∈actualOccupiedPaperReadList (Paper.fineSite m) q
      rw [hq]
      exact Or.inr he
    · have hroute:actualHardEntryRoute432 N tag m (some i) ε=.inr i::q:=by
        simp [actualHardEntryRoute432,q,h]
      rw [hroute] at he
      simp only [actualOccupiedPaperReadList,actualOccupiedPaperPositiveRead,
        actualOccupiedPaperEnd,add_sub_cancel_right,List.mem_cons] at he
      rcases he with he|he
      · rw [he]
        exact actualFixedHardFirstLinkMem432 N tag m i
      · exact Finset.mem_biUnion.mpr ⟨ε,Finset.mem_univ _,List.mem_toFinset.mpr he⟩

/-- Every original internal tree edge is read by either new
entry-to-ε or entry-to-odd-root path. This proves rerooting
changes no fixed hard internal edge roster. -/
theorem actualFixedHardReadInEntry432
    (tag:ActualFixedHardTreeTag432 N)(m:Paper.Lattice N)
    (entry:Option (Fin 4))(ε:ActualHardCellBits432)(e:FineLink N)
    (he:e∈actualOccupiedPaperReadList (Paper.fineSite m) (actualHardLocalRoute432 N tag m ε)):
    e∈actualOccupiedPaperReadList (actualHardCellEncode432 N m (actualHardEntryBits432 entry))
      (actualHardEntryRoute432 N tag m entry ε) ∨
    e∈actualOccupiedPaperReadList (actualHardCellEncode432 N m (actualHardEntryBits432 entry))
      (actualHardEntryRoute432 N tag m entry 0):=by
  cases entry with
  | none=>left; simpa [actualHardEntryBits432,actualHardEntryRoute432,
      actualHardCellEncodeZero432] using he
  | some i=>
    let q:=actualHardLocalRoute432 N tag m ε
    by_cases h:q.head?=some (.inl i)
    · have hq:q=.inl i::q.tail:=by cases he:q <;> simp_all
      change e∈actualOccupiedPaperReadList (Paper.fineSite m) q at he
      rw [hq] at he
      rcases he with he|he
      · right
        simp [actualHardEntryRoute432,actualHardLocalRouteZero432,
          actualHardEntryBits432,actualHardCellEncodeSingle432,
          actualOccupiedPaperReadList,actualOccupiedPaperPositiveRead,actualOccupiedPaperEnd,he]
      · left
        simpa [actualHardEntryRoute432,q,h,actualHardEntryBits432,
          actualHardCellEncodeSingle432,actualOccupiedPaperReadList,
          actualOccupiedPaperPositiveRead,actualOccupiedPaperEnd] using he
    · left
      simp [actualHardEntryRoute432,q,h,actualHardEntryBits432,
        actualHardCellEncodeSingle432,actualOccupiedPaperReadList,
        actualOccupiedPaperPositiveRead,actualOccupiedPaperEnd,he]

/-- Every second physical edge on the given true MID route is
present in the actual compound through-route. -/
theorem actualCompoundSecondReadThrough432
    (tag:ActualFixedHardTreeTag432 N)(m:Paper.Lattice N)(entry:Option (Fin 4))
    (p:List Step)(l:CoarseLink N)
    (hl:l∈actualOccupiedPaperReadList m p):
    secondLink N l∈actualOccupiedPaperReadList
      (actualHardCellEncode432 N m (actualHardEntryBits432 entry))
      (actualCompoundThrough432 N tag m entry p):=by
  induction p generalizing m entry with
  | nil=>simp [actualOccupiedPaperReadList] at hl
  | cons s p ih=>
    simp only [actualOccupiedPaperReadList,List.mem_cons] at hl
    simp only [actualCompoundThrough432,actualPermittedReadListAppend432,
      actualHardEntryRouteEnd432,actualOccupiedPaperReadList,List.mem_append,
      actualOccupiedPaperRouteEnd,actualCompoundSecondCrossEnd432,List.mem_cons,List.not_mem_nil,
      or_false]
    rcases hl with hl|hl
    · exact Or.inr (Or.inl (by rw [hl,actualCompoundSecondCrossRead432]))
    · exact Or.inr (Or.inr (ih _ _ hl))

/-- Conversely each physical through-route read is either in the
unchanged fixed hard local edge bank or the designated second
link of an actual stored MID path step. -/
theorem actualCompoundThroughReadRoster432
    (tag:ActualFixedHardTreeTag432 N)(m:Paper.Lattice N)(entry:Option (Fin 4))
    (p:List Step)(e:FineLink N)
    (he:e∈actualOccupiedPaperReadList
      (actualHardCellEncode432 N m (actualHardEntryBits432 entry))
      (actualCompoundThrough432 N tag m entry p)):
    e∈actualFixedHardTreeLinks432 N tag ∨
      ∃l∈actualOccupiedPaperReadList m p,e=secondLink N l:=by
  induction p generalizing m entry with
  | nil=>simp [actualCompoundThrough432,actualOccupiedPaperReadList] at he
  | cons s p ih=>
    simp only [actualCompoundThrough432,actualPermittedReadListAppend432,
      actualHardEntryRouteEnd432,actualOccupiedPaperReadList,List.mem_append,
      actualOccupiedPaperRouteEnd,actualCompoundSecondCrossEnd432,
      List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with he|he|he
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨m,Finset.mem_univ _,
        actualHardEntryReadsInFixed432 N tag m entry
          (actualHardEntryBits432 (actualCompoundExit432 s)) e he⟩)
    · exact Or.inr ⟨actualOccupiedPaperPositiveRead m s,
        by simp [actualOccupiedPaperReadList],he.trans (actualCompoundSecondCrossRead432 N m s)⟩
    · rcases ih _ _ he with hh|⟨l,hl,h⟩
      · exact Or.inl hh
      · exact Or.inr ⟨l,by simp [actualOccupiedPaperReadList,hl],h⟩

variable (M:ℕ+) (L:ℕ)

def actualPermittedMIDTreeLinks432
    (hL:0<L)(cutN:Paper.Lattice N)(tag:ActualPermittedMIDTreeTag432 M):
    Finset (CoarseLink N):=
  Finset.univ.biUnion (fun m:Paper.Lattice N=>
    (actualOccupiedPaperReadList (actualPermittedMIDTreeRoot432 N M L cutN m)
      (actualPermittedMIDTreeRoute432 N M L hL cutN tag m)).toFinset)

/-- Physical generated forest edge roster is contained in the
literal fixed-hard tree roster and actual MID second links. -/
theorem actualPermittedCompoundLinksSubset432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M):
    actualOrdinaryStationaryTreeLinks
      (actualPermittedCompoundForest432 N M L hL hNM cutN hardTag midTag)⊆
      actualFixedHardTreeLinks432 N hardTag∪
        (actualPermittedMIDTreeLinks432 N M L hL cutN midTag).image (secondLink N):=by
  intro e he
  obtain ⟨x,hx,he⟩:=Finset.mem_biUnion.mp he
  have he:=List.mem_toFinset.mp he
  let m:=hardMidParent N x
  let m0:=actualPermittedMIDTreeRoot432 N M L cutN m
  let p:=actualPermittedMIDTreeRoute432 N M L hL cutN midTag m
  let ε:=actualHardCellBits432 N x
  change e∈actualOccupiedPaperReadList (Paper.fineSite m0)
    (actualCompoundFullRoute432 N hardTag m0 none p ε) at he
  rw [←actualHardCellEncodeZero432,←show actualHardEntryBits432 none=0 from rfl,
    actualCompoundFullRoute432,actualPermittedReadListAppend432,
    actualCompoundThroughEnd432] at he
  rcases List.mem_append.mp he with ht|hi
  · rcases actualCompoundThroughReadRoster432 N hardTag m0 none p e ht with h|⟨l,hl,h⟩
    · exact Finset.mem_union_left _ h
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨l,Finset.mem_biUnion.mpr
        ⟨m,Finset.mem_univ _,List.mem_toFinset.mpr hl⟩,h.symm⟩
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨actualOccupiedPaperRouteEnd m0 p,Finset.mem_univ _,
        actualHardEntryReadsInFixed432 N hardTag _ _ _ e hi⟩)

/-- Reverse MID inclusion: choose the odd-root raw vertex of
the actual MID route's target cell. Every designated second
edge along that true MID route belongs to the generated path. -/
theorem actualPermittedCompoundSecondLinksSubset432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M):
    (actualPermittedMIDTreeLinks432 N M L hL cutN midTag).image (secondLink N)⊆
      actualOrdinaryStationaryTreeLinks
        (actualPermittedCompoundForest432 N M L hL hNM cutN hardTag midTag):=by
  intro e he
  obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp he
  obtain ⟨m,hm,hl⟩:=Finset.mem_biUnion.mp hl
  let x:=actualHardCellEncode432 N m 0
  let m0:=actualPermittedMIDTreeRoot432 N M L cutN m
  let p:=actualPermittedMIDTreeRoute432 N M L hL cutN midTag m
  apply Finset.mem_biUnion.mpr
  refine ⟨x,Finset.mem_univ _,List.mem_toFinset.mpr ?_⟩
  simp only [actualPermittedCompoundForest432,actualPermittedCompoundRoot432,
    actualPermittedCompoundRoute432,x,actualHardCellEncodeParent432,actualHardCellEncodeBits432]
  change secondLink N l∈actualOccupiedPaperReadList (Paper.fineSite m0)
    (actualCompoundFullRoute432 N hardTag m0 none p 0)
  rw [←actualHardCellEncodeZero432,←show actualHardEntryBits432 none=0 from rfl,
    actualCompoundFullRoute432,actualPermittedReadListAppend432]
  exact List.mem_append_left _ (actualCompoundSecondReadThrough432 N hardTag m0 none p l
    (List.mem_toFinset.mp hl))

/-- Reverse hard-tree inclusion: for the cell m, the actual
MID traversal has a fixed entry. The true internal tree edge
is recovered in the route to ε or to the odd root. -/
theorem actualPermittedCompoundHardLinksSubset432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M):
    actualFixedHardTreeLinks432 N hardTag⊆
      actualOrdinaryStationaryTreeLinks
        (actualPermittedCompoundForest432 N M L hL hNM cutN hardTag midTag):=by
  intro e he
  obtain ⟨m,hm,he⟩:=Finset.mem_biUnion.mp he
  obtain ⟨ε,hε,he⟩:=Finset.mem_biUnion.mp he
  let m0:=actualPermittedMIDTreeRoot432 N M L cutN m
  let p:=actualPermittedMIDTreeRoute432 N M L hL cutN midTag m
  let entry:=actualCompoundEndEntry432 none p
  have henter:actualOccupiedPaperRouteEnd m0 p=m:=
    actualPermittedMIDTreeRouteEnd432 N M L hL hNM cutN midTag m
  have hread:=actualFixedHardReadInEntry432 N hardTag m entry ε e (List.mem_toFinset.mp he)
  have hfinish (b:ActualHardCellBits432)
      (hb:e∈actualOccupiedPaperReadList (actualHardCellEncode432 N m (actualHardEntryBits432 entry))
        (actualHardEntryRoute432 N hardTag m entry b)):
      e∈actualOrdinaryStationaryTreeLinks
        (actualPermittedCompoundForest432 N M L hL hNM cutN hardTag midTag):=by
    let x:=actualHardCellEncode432 N m b
    apply Finset.mem_biUnion.mpr
    refine ⟨x,Finset.mem_univ _,List.mem_toFinset.mpr ?_⟩
    simp only [actualPermittedCompoundForest432,actualPermittedCompoundRoot432,
      actualPermittedCompoundRoute432,x,actualHardCellEncodeParent432,actualHardCellEncodeBits432]
    change e∈actualOccupiedPaperReadList (Paper.fineSite m0)
      (actualCompoundFullRoute432 N hardTag m0 none p b)
    rw [←actualHardCellEncodeZero432,←show actualHardEntryBits432 none=0 from rfl,
      actualCompoundFullRoute432,actualPermittedReadListAppend432,
      actualCompoundThroughEnd432,henter]
    exact List.mem_append_right _ hb
  rcases hread with h|h
  · exact hfinish ε h
  · exact hfinish 0 h

theorem actualPermittedCompoundForestExactLinks432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M):
    actualOrdinaryStationaryTreeLinks
      (actualPermittedCompoundForest432 N M L hL hNM cutN hardTag midTag)=
      actualFixedHardTreeLinks432 N hardTag∪
        (actualPermittedMIDTreeLinks432 N M L hL cutN midTag).image (secondLink N):=by
  apply Finset.Subset.antisymm
  · exact actualPermittedCompoundLinksSubset432 N M L hL hNM cutN hardTag midTag
  · exact Finset.union_subset
      (actualPermittedCompoundHardLinksSubset432 N M L hL hNM cutN hardTag midTag)
      (actualPermittedCompoundSecondLinksSubset432 N M L hL hNM cutN hardTag midTag)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardEntryReadsInFixed432
#print axioms Step17Source.Occupied.HardTwo.actualFixedHardReadInEntry432
#print axioms Step17Source.Occupied.HardTwo.actualCompoundSecondReadThrough432

#print axioms Step17Source.Occupied.HardTwo.actualPermittedCompoundForestExactLinks432
