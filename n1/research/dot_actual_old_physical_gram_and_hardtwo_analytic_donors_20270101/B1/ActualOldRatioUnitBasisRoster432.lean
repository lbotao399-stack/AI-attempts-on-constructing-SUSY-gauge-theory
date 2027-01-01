import ActualOldRatioOptionalUnitProvenanceInsert432

/-! Literal actual finite provenance roster. Every fixed-length
list of basis-split pairs occurs exactly once. The unit insertion
retains an actual list index and its only canonical empty first
basis split; no arbitrary aggregation over a provenance.
Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
local notation "Roster"=>actualOldInheritedProvenanceRoster432 (N:=N)

theorem actualOldRatioProvenanceRosterMem432(n:ℕ)(bs:List(Basis×Basis)):
    bs∈Roster n↔bs.length=n:=by
  classical
  induction n generalizing bs with
  | zero=>cases bs <;> simp [actualOldInheritedProvenanceRoster432]
  | succ n ih=>
    cases bs with
    | nil=>simp [actualOldInheritedProvenanceRoster432]
    | cons p ps=>simp [actualOldInheritedProvenanceRoster432,ih]

theorem actualOldRatioUnitBasisInsertLength432(k:ℕ)(A:Basis)
    (bs:List(Basis×Basis))(hk:k≤bs.length):
    (actualOldRatioInsertUnitBasis432 k A bs).length=bs.length+1:=by
  induction k generalizing A bs with
  | zero=>rfl
  | succ k ih=>
    cases bs with
    | nil=>simp at hk
    | cons p ps=>
      rcases p with ⟨B,C⟩
      simp only [actualOldRatioInsertUnitBasis432,List.length_cons]
      rw [ih C ps (by simpa using hk)]

theorem actualOldRatioUnitBasisEraseInserted432(k:ℕ)(A:Basis)
    (bs:List(Basis×Basis))(hk:k≤bs.length):
    (actualOldRatioInsertUnitBasis432 k A bs).eraseIdx k=bs:=by
  induction k generalizing A bs with
  | zero=>rfl
  | succ k ih=>
    cases bs with
    | nil=>simp at hk
    | cons p ps=>
      rcases p with ⟨B,C⟩
      simp [actualOldRatioInsertUnitBasis432,ih C ps (by simpa using hk)]

theorem actualOldRatioUnitBasisInsertRoster432(n k:ℕ)(A:Basis)
    (hk:k≤n)(bs:List(Basis×Basis))(hbs:bs∈Roster n):
    actualOldRatioInsertUnitBasis432 k A bs∈Roster (n+1):=by
  have hlen:bs.length=n:=(actualOldRatioProvenanceRosterMem432 n bs).mp hbs
  apply (actualOldRatioProvenanceRosterMem432 (n+1) _).mpr
  rw [actualOldRatioUnitBasisInsertLength432 k A bs (hlen.symm ▸ hk),hlen]

def actualOldRatioUnitBasisRosterEmbedding432(n k:ℕ)(A:Basis)(hk:k≤n):
    {bs:List(Basis×Basis)//bs∈Roster n}↪
      {bs:List(Basis×Basis)//bs∈Roster (n+1)} where
  toFun bs:=⟨actualOldRatioInsertUnitBasis432 k A bs.val,
    actualOldRatioUnitBasisInsertRoster432 n k A hk bs.val bs.property⟩
  inj' bs cs he:=by
    apply Subtype.ext
    have h1:bs.val.length=n:=(actualOldRatioProvenanceRosterMem432 n bs.val).mp bs.property
    have h2:cs.val.length=n:=(actualOldRatioProvenanceRosterMem432 n cs.val).mp cs.property
    have h:=congrArg (fun l:List(Basis×Basis)=>l.eraseIdx k) (congrArg Subtype.val he)
    simpa only [actualOldRatioUnitBasisEraseInserted432 k A bs.val (h1.symm ▸ hk),
      actualOldRatioUnitBasisEraseInserted432 k A cs.val (h2.symm ▸ hk)] using h

end
end Step17Source.Occupied.Marked
