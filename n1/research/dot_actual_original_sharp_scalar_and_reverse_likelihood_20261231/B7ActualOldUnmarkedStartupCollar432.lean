import ActualOldMergedKCollarReplacement432

/-! Literal old original startup unmarked extra plaquette factor:
untouched positive plaquettes supply good log k, touched ones
remain as whole factors on the actual final merged K owner
roster. Coverage is the TRUE original final packing. No
division at collar zeros, no operator product over initial
owners. Actual represented Wilson and whole repair base stay
separate on the same final selected keys. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped BigOperators
variable {n:ℕ}[NeZero n](D:ActualOldStartupFlagGeometry432 (n:=n))

def actualOldStartupTouchedPlaquettes432:Finset (OldPlaquetteIndex n):=
  Finset.univ.filter (actualOldStartupTouched432 D.flags)

def actualOldStartupUntouchedPositivePlaquettes432:Finset (OldPlaquetteIndex n):=
  Finset.univ.filter fun p=>p.2.1<p.2.2 ∧ ¬actualOldStartupTouched432 D.flags p

/-- Actual good logarithm only on its original untouched
positive plaquette and positive collar domain. Do not extend
it to touched plaquettes or evaluate a log through a zero. -/
def actualOldStartupRegularCollarLog432 (U:Config n):ℂ:=
  ∑p∈actualOldStartupUntouchedPositivePlaquettes432 D,
    Complex.log (actualOldCollarFactor432 p U)

/-- Reconstruct the actual touched central collar roster from
the whole FINAL selected merged K keys. Only this scalar
union is regrouped, not their exterior operators. -/
def actualOldStartupFinalTouchedPlaquettes432
    {K:Type}[DecidableEq K](R:ActualOldMergedSelectedKRoster432 D K):
    Finset (OldPlaquetteIndex n):=
  R.keys.toFinset.biUnion fun i=>actualOldMergedKCollarRoster432 D (R.members i)

theorem actualOldStartupFinalTouchedCoverage432
    {K:Type}[DecidableEq K](R:ActualOldMergedSelectedKRoster432 D K)
    (hCover:∀p:OldPlaquetteIndex n,∀hp:actualOldStartupTouched432 D.flags p,
      ∃i∈R.keys,D.owner432 p hp∈R.members i):
    actualOldStartupFinalTouchedPlaquettes432 D R=
      actualOldStartupTouchedPlaquettes432 D:=by
  ext p
  simp only [actualOldStartupFinalTouchedPlaquettes432,
    actualOldStartupTouchedPlaquettes432,Finset.mem_biUnion,
    List.mem_toFinset,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,hp⟩
    obtain ⟨B,hB,h⟩:=(actualOldMergedKCollarMem432 D _ p).mp hp
    obtain ⟨ht,_⟩:=(actualOldOwnedCollarRoster_mem432 D B p).mp h
    exact ht
  · intro hp
    obtain ⟨i,hi,hm⟩:=hCover p hp
    exact ⟨i,hi,(actualOldMergedKCollarOwned432 D _ p hp).mpr hm⟩

/-- Every actual collar p lies in only one final decorated
K key: true member disjointness and actual owner uniqueness
are the existing original generated source, not a new seed. -/
theorem actualOldStartupFinalTouchedDisjoint432
    {K:Type}[DecidableEq K](R:ActualOldMergedSelectedKRoster432 D K)
    (i j:K)(hi:i∈R.keys)(hj:j∈R.keys)(hij:i≠j):
    Disjoint (actualOldMergedKCollarRoster432 D (R.members i))
      (actualOldMergedKCollarRoster432 D (R.members j)):=by
  apply Finset.disjoint_left.mpr
  intro p hpi hpj
  exact hij (actualOldMergedCollarUnique432 D R p i j hi hj hpi hpj)

/-- Exact actual positive untouched log contributes its whole
finite collar factor. hGood is the strict source positivity
on this actual untouched good branch (true chord≤t); there
is no assumption about touched factors. -/
theorem actualOldStartupRegularCollarExp432 (U:Config n)
    (hGood:∀p∈actualOldStartupUntouchedPositivePlaquettes432 D,
      actualOldCollarFactor432 p U≠0):
    Complex.exp (actualOldStartupRegularCollarLog432 D U)=
      ∏p∈actualOldStartupUntouchedPositivePlaquettes432 D,
        actualOldCollarFactor432 p U:=by
  unfold actualOldStartupRegularCollarLog432
  rw [Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro p hp
  exact Complex.exp_log (hGood p hp)

/-- Exact finite regroup of final merged collar scalars; uses
the TRUE final coverage and no root/halo incidence multiplicity. -/
theorem actualOldStartupFinalCollarScalarProduct432
    {K:Type}[DecidableEq K](R:ActualOldMergedSelectedKRoster432 D K)
    (hCover:∀p:OldPlaquetteIndex n,∀hp:actualOldStartupTouched432 D.flags p,
      ∃i∈R.keys,D.owner432 p hp∈R.members i)
    (U:Config n):
    (∏i∈R.keys.toFinset,actualOldMergedKCollarScalar432 D R U i)=
      ∏p∈actualOldStartupTouchedPlaquettes432 D,actualOldCollarFactor432 p U:=by
  rw [←actualOldStartupFinalTouchedCoverage432 D R hCover]
  unfold actualOldStartupFinalTouchedPlaquettes432 actualOldMergedKCollarScalar432
  rw [Finset.prod_biUnion]
  intro i hi j hj hn
  exact actualOldStartupFinalTouchedDisjoint432 D R i j
    (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj) hn

def actualOldStartupAllPositivePlaquettes432:Finset (OldPlaquetteIndex n):=
  Finset.univ.filter fun p=>p.2.1<p.2.2

theorem actualOldStartupPlaquettePartition432:
    actualOldStartupUntouchedPositivePlaquettes432 D∪
        actualOldStartupTouchedPlaquettes432 D=
      actualOldStartupAllPositivePlaquettes432 (n:=n):=by
  ext p
  simp only [actualOldStartupUntouchedPositivePlaquettes432,
    actualOldStartupTouchedPlaquettes432,actualOldStartupAllPositivePlaquettes432,
    Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro (h|h)
    · exact h.1
    · exact h.1
  · intro hp
    by_cases ht:actualOldStartupTouched432 D.flags p
    · exact Or.inr ht
    · exact Or.inl ⟨hp,ht⟩

theorem actualOldStartupPlaquettePartitionDisjoint432:
    Disjoint (actualOldStartupUntouchedPositivePlaquettes432 D)
      (actualOldStartupTouchedPlaquettes432 D):=by
  apply Finset.disjoint_left.mpr
  intro p hp ht
  exact ((Finset.mem_filter.mp hp).2.2) ((Finset.mem_filter.mp ht).2)

/-- All original positive plaquette extra factors once: good
log plus whole final merged collar scalars, zero safe. -/
theorem actualOldStartupUnmarkedCollarScalarExact432
    {K:Type}[DecidableEq K](R:ActualOldMergedSelectedKRoster432 D K)
    (hCover:∀p:OldPlaquetteIndex n,∀hp:actualOldStartupTouched432 D.flags p,
      ∃i∈R.keys,D.owner432 p hp∈R.members i)(U:Config n)
    (hGood:∀p∈actualOldStartupUntouchedPositivePlaquettes432 D,
      actualOldCollarFactor432 p U≠0):
    Complex.exp (actualOldStartupRegularCollarLog432 D U)*
      (∏i∈R.keys.toFinset,actualOldMergedKCollarScalar432 D R U i)=
      ∏p∈actualOldStartupAllPositivePlaquettes432 (n:=n),actualOldCollarFactor432 p U:=by
  rw [actualOldStartupRegularCollarExp432 D U hGood,
    actualOldStartupFinalCollarScalarProduct432 D R hCover U,
    ←Finset.prod_union (actualOldStartupPlaquettePartitionDisjoint432 D),
    actualOldStartupPlaquettePartition432 D]

/-- Actual source for the unmarked collar pair. Every final
whole K base is the genuine already decorated Wilson/repair
coefficient with collar scalar not yet multiplied, not a
quotient of a K value at a collar zero. Keep original
final ordered K list; no factorization of base by owner. -/
def actualOldStartupUnmarkedCollarK432
    {K:Type}(R:ActualOldMergedSelectedKRoster432 D K)
    (U:Config n)(base:K→OldInheritedExt432 n):OldInheritedExt432 n:=
  actualOldMergedKProduct432 D R U base none

end Step17Source.Occupied.Marked
