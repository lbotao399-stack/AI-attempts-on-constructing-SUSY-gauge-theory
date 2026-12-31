import ActualOldCompleteMarkedPathScalarReadEq432

/-! General original startup §4 merged K component.
Initial true flag-halo owners may merge through actual
correction, rotation and selection reads. Keep the ORIGINAL
whole selected final K exterior coefficient and ordered K
list. Only the central existing collar scalar is extracted as
a product over the member owner roster; no independent owner
operator factorization is asserted. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n](D:ActualOldStartupFlagGeometry432 (n:=n))

def actualOldMergedKCollarRoster432(owners:Finset D.Owner432):Finset (OldPlaquetteIndex n):=
  owners.biUnion (actualOldOwnedCollarRoster432 D)

theorem actualOldMergedKCollarMem432(owners:Finset D.Owner432)(p:OldPlaquetteIndex n):
    p∈actualOldMergedKCollarRoster432 D owners↔
      ∃A∈owners,p∈actualOldOwnedCollarRoster432 D A:=
  Finset.mem_biUnion

theorem actualOldMergedKCollarOwned432(owners:Finset D.Owner432)
    (p:OldPlaquetteIndex n)(hp:actualOldStartupTouched432 D.flags p):
    p∈actualOldMergedKCollarRoster432 D owners↔D.owner432 p hp∈owners:=by
  constructor
  · intro h
    obtain ⟨A,hA,ha⟩:=(actualOldMergedKCollarMem432 D owners p).mp h
    have he:=actualOldOwnedCollarRoster_unique432 D A (D.owner432 p hp) p ha
      (actualOldOwnedCollarRoster_own432 D p hp)
    exact he ▸ hA
  · intro h
    exact (actualOldMergedKCollarMem432 D owners p).mpr
      ⟨D.owner432 p hp,h,actualOldOwnedCollarRoster_own432 D p hp⟩

/-- These are the true already selected original final K keys
(not newly created owner products). The constituent flag-halo
owner sets are disjoint between those actual selected K keys
because their full decorated supports are disjoint. -/
structure ActualOldMergedSelectedKRoster432(K:Type) where
  keys:List K
  nodup:keys.Nodup
  members:K→Finset D.Owner432
  disjoint:∀i∈keys,∀j∈keys,i≠j→Disjoint (members i) (members j)

variable {K:Type}(R:ActualOldMergedSelectedKRoster432 D K)

theorem actualOldMergedOwnerUnique432(A:D.Owner432)(i j:K)
    (hi:i∈R.keys)(hj:j∈R.keys)
    (ha:A∈R.members i)(hb:A∈R.members j):i=j:=by
  by_contra hn
  exact (Finset.disjoint_left.mp (R.disjoint i hi j hj hn)) ha hb

theorem actualOldMergedCollarUnique432(p:OldPlaquetteIndex n)(i j:K)
    (hi:i∈R.keys)(hj:j∈R.keys)
    (ha:p∈actualOldMergedKCollarRoster432 D (R.members i))
    (hb:p∈actualOldMergedKCollarRoster432 D (R.members j)):i=j:=by
  obtain ⟨A,hA,ha⟩:=(actualOldMergedKCollarMem432 D _ p).mp ha
  obtain ⟨B,hB,hb⟩:=(actualOldMergedKCollarMem432 D _ p).mp hb
  have he:=actualOldOwnedCollarRoster_unique432 D A B p ha hb
  exact actualOldMergedOwnerUnique432 D R A i j hi hj hA (he.symm ▸ hB)

/-- Exact full merged K central collar factor, each p once via
the finite union, regardless number of attached original roots. -/
def actualOldMergedKCollarScalar432(U:Config n)(i:K):ℂ:=
  ∏p∈actualOldMergedKCollarRoster432 D (R.members i),actualOldCollarFactor432 p U

def actualOldMergedKValue432(U:Config n)
    (base:K→OldInheritedExt432 n)
    (hit:Option (D.Owner432×OldPlaquetteIndex n×ℂ))(i:K):OldInheritedExt432 n:=
  (match hit with
    | none=>actualOldMergedKCollarScalar432 D R U i
    | some (A,p,v)=>if A∈R.members i ∧ p∈actualOldMergedKCollarRoster432 D (R.members i) then
        v*∏q∈(actualOldMergedKCollarRoster432 D (R.members i)).erase p,
          actualOldCollarFactor432 q U
      else actualOldMergedKCollarScalar432 D R U i) • base i

def actualOldMergedKProduct432(U:Config n)(base:K→OldInheritedExt432 n)
    (hit:Option (D.Owner432×OldPlaquetteIndex n×ℂ)):OldInheritedExt432 n:=
  (R.keys.map (actualOldMergedKValue432 D R U base hit)).prod

theorem actualOldMergedKValueAway432(U:Config n)(base:K→OldInheritedExt432 n)
    (A:D.Owner432)(p:OldPlaquetteIndex n)(v:ℂ)(i:K)(hn:A∉R.members i):
    actualOldMergedKValue432 D R U base (some (A,p,v)) i=
      actualOldMergedKValue432 D R U base none i:=by
  simp [actualOldMergedKValue432,hn]

theorem actualOldMergedKValueOwn432(U:Config n)(base:K→OldInheritedExt432 n)
    (p:OldPlaquetteIndex n)(hp:actualOldStartupTouched432 D.flags p)(v:ℂ)(i:K)
    (ha:D.owner432 p hp∈R.members i):
    actualOldMergedKValue432 D R U base (some (D.owner432 p hp,p,v)) i=
      (v*∏q∈(actualOldMergedKCollarRoster432 D (R.members i)).erase p,
        actualOldCollarFactor432 q U) • base i:=by
  simp [actualOldMergedKValue432,ha,(actualOldMergedKCollarOwned432 D _ p hp).mpr ha]

/-- Any other selected original merged K key is unaffected.
No operator product over constituent owners is used. -/
theorem actualOldMergedKOtherUnchanged432(U:Config n)(base:K→OldInheritedExt432 n)
    (p:OldPlaquetteIndex n)(hp:actualOldStartupTouched432 D.flags p)(v:ℂ)(i j:K)
    (hi:i∈R.keys)(hj:j∈R.keys)(hne:i≠j)(ha:D.owner432 p hp∈R.members i):
    actualOldMergedKValue432 D R U base (some (D.owner432 p hp,p,v)) j=
      actualOldMergedKValue432 D R U base none j:=by
  apply actualOldMergedKValueAway432
  intro hb
  exact hne (actualOldMergedOwnerUnique432 D R _ i j hi hj ha hb)

theorem actualOldMergedKActualMarkUnique432(p:OldPlaquetteIndex n)
    (hp:actualOldStartupTouched432 D.flags p)
    (hex:∃i∈R.keys,D.owner432 p hp∈R.members i):
    ∃!i:K,i∈R.keys∧p∈actualOldMergedKCollarRoster432 D (R.members i):=by
  obtain ⟨i,hi,ha⟩:=hex
  refine ⟨i,⟨hi,(actualOldMergedKCollarOwned432 D _ p hp).mpr ha⟩,?_⟩
  intro j hj
  exact actualOldMergedCollarUnique432 D R p j i hj.1 hi hj.2
    ((actualOldMergedKCollarOwned432 D _ p hp).mpr ha)

end
end Step17Source.Occupied.Marked
