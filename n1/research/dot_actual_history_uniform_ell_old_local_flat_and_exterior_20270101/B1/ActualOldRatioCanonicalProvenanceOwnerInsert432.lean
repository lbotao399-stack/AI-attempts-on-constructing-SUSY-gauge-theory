import ActualOldRatioUnitBasisRoster432
import ActualOldProvenanceSlotOwner432

/-! The actual old noncolliding basis provenance and unique
numbered physical slot owner is unaffected by inserting a
current ratio unit (which has empty first basis subset).
Only the numerical ordinal shifts. Actual old owner law and
comparison region remain separate, no artificial sender move.
Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))

theorem actualOldRatioValidBasisInsertIff432(A:Basis)(bs:List(Basis×Basis))
    (k:ℕ)(hk:k≤bs.length):
    actualOldValidBasisProvenance432 A (actualOldRatioInsertUnitBasis432 k A bs)↔
      actualOldValidBasisProvenance432 A bs:=by
  induction k generalizing A bs with
  | zero=>simp [actualOldRatioInsertUnitBasis432,actualOldValidBasisProvenance432]
  | succ k ih=>
    cases bs with
    | nil=>simp at hk
    | cons p ps=>
      rcases p with ⟨B,C⟩
      simp [actualOldRatioInsertUnitBasis432,actualOldValidBasisProvenance432,
        ih C ps (by simpa using hk)]

/-- The actual inserted list index shift on every genuine
old basis split; this is NOT a physical slot permutation. -/
def actualOldRatioInsertBasisOrdinal432(A:Basis)(bs:List(Basis×Basis))
    (k:ℕ)(hk:k≤bs.length)(i:Fin bs.length):
    Fin (actualOldRatioInsertUnitBasis432 k A bs).length:=
  ⟨if i.val<k then i.val else i.val+1,by
    rw [actualOldRatioUnitBasisInsertLength432 k A bs hk]
    split <;> omega⟩

theorem actualOldRatioInsertedBasisOrdinalGet432(A:Basis)(bs:List(Basis×Basis))
    (k:ℕ)(hk:k≤bs.length)(i:Fin bs.length):
    (actualOldRatioInsertUnitBasis432 k A bs).get
      (actualOldRatioInsertBasisOrdinal432 A bs k hk i)=bs.get i:=by
  induction k generalizing A bs i with
  | zero=>simp [actualOldRatioInsertUnitBasis432,actualOldRatioInsertBasisOrdinal432]
  | succ k ih=>
    cases bs with
    | nil=>exact Fin.elim0 i
    | cons p ps=>
      rcases p with ⟨B,C⟩
      refine Fin.cases ?_ (fun j=>?_ ) i
      · simp [actualOldRatioInsertUnitBasis432,actualOldRatioInsertBasisOrdinal432]
      · simpa [actualOldRatioInsertUnitBasis432,actualOldRatioInsertBasisOrdinal432,
          Nat.succ_lt_succ_iff] using ih C ps (by simpa using hk) j

theorem actualOldRatioInsertedProvenanceOwner432(A:Basis)(bs:List(Basis×Basis))
    (k:ℕ)(hk:k≤bs.length)(hv:actualOldValidBasisProvenance432 A bs)(a:↥A):
    actualOldProvenanceOwner432 A (actualOldRatioInsertUnitBasis432 k A bs)
      ((actualOldRatioValidBasisInsertIff432 A bs k hk).mpr hv) a=
      actualOldRatioInsertBasisOrdinal432 A bs k hk (actualOldProvenanceOwner432 A bs hv a):=by
  let hv':= (actualOldRatioValidBasisInsertIff432 A bs k hk).mpr hv
  let i:=actualOldProvenanceOwner432 A bs hv a
  have hi:a.val∈(bs.get i).1:=actualOldProvenanceOwner_mem432 A bs hv a
  have hi':a.val∈((actualOldRatioInsertUnitBasis432 k A bs).get
      (actualOldRatioInsertBasisOrdinal432 A bs k hk i)).1:=by
    rw [actualOldRatioInsertedBasisOrdinalGet432]
    exact hi
  obtain ⟨j,hj,hu⟩:=actualOldValidBasisProvenance_uniqueOwner432 A
    (actualOldRatioInsertUnitBasis432 k A bs) hv' a.val a.property
  exact (hu _ (actualOldProvenanceOwner_mem432 A _ hv' a)).trans (hu _ hi').symm

end
end Step17Source.Occupied.Marked
