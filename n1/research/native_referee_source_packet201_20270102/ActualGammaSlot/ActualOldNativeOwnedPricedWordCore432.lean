import OriginalActualThreeListArgumentMatrices948
namespace Step17Source.Occupied.Marked
open OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {F Read Chart Region:Type}[Fintype F][DecidableEq F][LinearOrder F]
abbrev PhysicalComparisonTerm (F:Type*):=ℂ×List (SignedSlot F)
def actualComparisonTermJoin432 (a b:PhysicalComparisonTerm F):PhysicalComparisonTerm F:=
  (a.1*b.1,a.2++b.2)
structure ActualOldDuhamelReadWord432(F Read:Type) where
  term:PhysicalComparisonTerm F
  reads:List Read
def actualOldDuhamelReadWordJoin432(a b:ActualOldDuhamelReadWord432 F Read):
    ActualOldDuhamelReadWord432 F Read:=
  ⟨actualComparisonTermJoin432 a.term b.term,a.reads++b.reads⟩

def actualOldDuhamelReadWordExpansion432 :
    List (List (ActualOldDuhamelReadWord432 F Read))→List (ActualOldDuhamelReadWord432 F Read)
  | []=>[⟨(1,[]),[]⟩]
  | u::w=>u.flatMap fun t=>(actualOldDuhamelReadWordExpansion432 w).map
      (actualOldDuhamelReadWordJoin432 t)
structure ActualOldPricedNumberedWord432(F Read Chart:Type) where
  word:Chart→ActualOldDuhamelReadWord432 F Read
  raw:List (SignedSlot F)
  rawEq:∀z,(word z).term.2=raw
  price:ℝ
  bound:∀z,‖(word z).term.1‖≤price

def actualOldPricedWordJoin432
    (a b:ActualOldPricedNumberedWord432 F Read Chart)(z0:Chart):
    ActualOldPricedNumberedWord432 F Read Chart where
  word z:=actualOldDuhamelReadWordJoin432 (a.word z) (b.word z)
  raw:=a.raw++b.raw
  rawEq z:=by simp [actualOldDuhamelReadWordJoin432,actualComparisonTermJoin432,a.rawEq,b.rawEq]
  price:=a.price*b.price
  bound z:=by
    change ‖(a.word z).term.1*(b.word z).term.1‖≤a.price*b.price
    rw [norm_mul]
    exact mul_le_mul (a.bound z) (b.bound z) (norm_nonneg _)
      ((norm_nonneg _).trans (a.bound z0))

def actualOldPricedDuhamelExpansion432 (z0:Chart):
    List (List (ActualOldPricedNumberedWord432 F Read Chart))→
      List (ActualOldPricedNumberedWord432 F Read Chart)
  | []=>[⟨fun _=>⟨(1,[]),[]⟩,[],fun _=>rfl,1,fun _=>by simp⟩]
  | u::w=>u.flatMap fun t=>(actualOldPricedDuhamelExpansion432 z0 w).map
      (actualOldPricedWordJoin432 t · z0)

theorem actualOldPricedDuhamelExpansion_read432
    (z0 z:Chart)(regions:List (List (ActualOldPricedNumberedWord432 F Read Chart))):
    (actualOldPricedDuhamelExpansion432 z0 regions).map (fun t=>t.word z)=
      actualOldDuhamelReadWordExpansion432 (regions.map (fun r=>r.map (fun t=>t.word z))):=by
  induction regions with
  | nil=>rfl
  | cons u w ih=>
    simp only [actualOldPricedDuhamelExpansion432,actualOldDuhamelReadWordExpansion432,
      List.map_cons,List.map_flatMap,List.flatMap_map,List.map_map]
    apply List.flatMap_congr
    intro t _
    simpa only [actualOldPricedWordJoin432,List.map_map,Function.comp_def] using
      congrArg (List.map (actualOldDuhamelReadWordJoin432 (t.word z))) ih
structure ActualOldOwnedPricedWord432 (F Read Chart Region:Type) where
  value:ActualOldPricedNumberedWord432 F Read Chart
  letters:List (Region×SignedSlot F)
  erase:(letters.map Prod.snd)=value.raw

def actualOldOwnedPricedWord432 (r:Region)(v:ActualOldPricedNumberedWord432 F Read Chart):
    ActualOldOwnedPricedWord432 F Read Chart Region:=
  ⟨v,v.raw.map (fun a=>(r,a)),by simp [List.map_map]⟩

def actualOldOwnedPricedWordJoin432 (a b:ActualOldOwnedPricedWord432 F Read Chart Region)
    (z0:Chart):ActualOldOwnedPricedWord432 F Read Chart Region:=
  ⟨actualOldPricedWordJoin432 a.value b.value z0,a.letters++b.letters,
    by simp [actualOldPricedWordJoin432,a.erase,b.erase]⟩

def actualOldOwnedPricedDuhamelExpansion432 (z0:Chart):
    List (Region×List (ActualOldPricedNumberedWord432 F Read Chart))→
      List (ActualOldOwnedPricedWord432 F Read Chart Region)
  | []=>[⟨⟨fun _=>⟨(1,[]),[]⟩,[],fun _=>rfl,1,fun _=>by simp⟩,[],rfl⟩]
  | (r,u)::w=>u.flatMap (fun t=>(actualOldOwnedPricedDuhamelExpansion432 z0 w).map
      (actualOldOwnedPricedWordJoin432 (actualOldOwnedPricedWord432 r t) · z0))

theorem actualOldOwnedPricedDuhamelExpansion_erase432
    (z0:Chart)(regions:List (Region×List (ActualOldPricedNumberedWord432 F Read Chart))):
    (actualOldOwnedPricedDuhamelExpansion432 z0 regions).map (·.value)=
      actualOldPricedDuhamelExpansion432 z0 (regions.map Prod.snd):=by
  induction regions with
  | nil=>rfl
  | cons r rs ih=>
    rcases r with ⟨r,u⟩
    simp only [actualOldOwnedPricedDuhamelExpansion432,actualOldPricedDuhamelExpansion432,
      List.map_cons,List.map_flatMap,List.map_map]
    apply List.flatMap_congr
    intro t _
    simpa [actualOldOwnedPricedWordJoin432,actualOldOwnedPricedWord432,List.map_map,Function.comp_def] using
      congrArg (List.map (actualOldPricedWordJoin432 t · z0)) ih

def actualOldComparisonSignOccurrences432 (w:ActualOldOwnedPricedWord432 F Read Chart Region)
    (a:SignedSlot F):Finset (Fin w.letters.length):=
  Finset.univ.filter (fun i=>(w.letters.get i).2=a)

theorem actualOldComparisonSignOccurrences_nonempty432
    (w:ActualOldOwnedPricedWord432 F Read Chart Region)(a:SignedSlot F)(ha:a∈w.value.raw):
    (actualOldComparisonSignOccurrences432 w a).Nonempty:=by
  rw [←w.erase,List.mem_map] at ha
  obtain ⟨b,hb,he⟩:=ha
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hb
  refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  change (w.letters.get i).2=a
  rw [hi,he]

def actualOldComparisonSurvivorFirst432 (w:ActualOldOwnedPricedWord432 F Read Chart Region)
    (a:SignedSlot F)(ha:a∈w.value.raw):Fin w.letters.length:=
  (actualOldComparisonSignOccurrences432 w a).min'
    (actualOldComparisonSignOccurrences_nonempty432 w a ha)

theorem actualOldComparisonSurvivorFirst_mem432 (w:ActualOldOwnedPricedWord432 F Read Chart Region)
    (a:SignedSlot F)(ha:a∈w.value.raw):
    (w.letters.get (actualOldComparisonSurvivorFirst432 w a ha)).2=a:=by
  have hh:actualOldComparisonSurvivorFirst432 w a ha∈actualOldComparisonSignOccurrences432 w a:=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hh).2

theorem actualOldComparisonSurvivorFirst_le432 (w:ActualOldOwnedPricedWord432 F Read Chart Region)
    (a:SignedSlot F)(ha:a∈w.value.raw)(i:Fin w.letters.length)(hi:(w.letters.get i).2=a):
    actualOldComparisonSurvivorFirst432 w a ha ≤ i := by
  apply Finset.min'_le
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩

def actualOldComparisonSurvivorRegion432 (w:ActualOldOwnedPricedWord432 F Read Chart Region)
    (a:SignedSlot F)(ha:a∈w.value.raw):Region:=
  (w.letters.get (actualOldComparisonSurvivorFirst432 w a ha)).1

def actualOldComparisonCanonicalRegionOwner432
    [LinearOrder (SignedSlot F)](w:ActualOldOwnedPricedWord432 F Read Chart Region)
    (C:Finset (SignedSlot F))(hC:C⊆w.value.raw.toFinset)(a:↥C):Region:=
  actualOldComparisonSurvivorRegion432 w a.val (List.mem_toFinset.mp (hC a.property))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldPricedDuhamelExpansion_read432
#print axioms Step17Source.Occupied.Marked.actualOldOwnedPricedDuhamelExpansion_erase432
#print axioms Step17Source.Occupied.Marked.actualOldComparisonSurvivorFirst_mem432
#print axioms Step17Source.Occupied.Marked.actualOldComparisonSurvivorFirst_le432
#print axioms Step17Source.Occupied.Marked.actualOldComparisonCanonicalRegionOwner432
