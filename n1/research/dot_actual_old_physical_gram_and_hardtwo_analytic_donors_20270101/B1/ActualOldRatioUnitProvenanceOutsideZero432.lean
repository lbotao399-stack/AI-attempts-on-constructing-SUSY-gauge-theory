import ActualOldRatioUnitBasisRoster432

/-! In the actual longer provenance roster, every branch outside
the unique canonical inserted-unit image vanishes. Original
external insertion is fixed at its genuine empty split. This
holds before Wick/guard summation, even if the old bank depends
on the chosen branch; it uses no nonzero divisor. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
local notation "Bank"=>Finset Mark→OldInheritedExt432 N.val

theorem actualOldRatioUnitProvenanceOutsideZero432
    (odd:Mark→Bool)(w:List Bank)(k:ℕ)(hk:k≤w.length)
    (S:Finset Mark)(cs:List(Finset Mark×Finset Mark))(hc:cs.length=w.length)
    (A:Basis)(bs':List(Basis×Basis))(hb:bs'.length=w.length+1)
    (hn:bs'≠actualOldRatioInsertUnitBasis432 k A (bs'.eraseIdx k)):
    actualOldInheritedChosenProvenance432 odd
      (actualOldRatioInsertUnitRole432 k w) S
      (actualOldRatioInsertUnitExternal432 k S cs) A bs'=0:=by
  induction k generalizing w S cs A bs' with
  | zero=>
    cases bs' with
    | nil=>simp at hb
    | cons p ps=>
      rcases p with ⟨B,C⟩
      have hbad:¬(B=∅∧C=A):=by
        rintro ⟨rfl,rfl⟩
        exact hn rfl
      simp [actualOldRatioInsertUnitRole432,actualOldRatioInsertUnitExternal432,
        actualOldRatioOptionalUnitConsProvenance432,hbad]
  | succ k ih=>
    cases w with
    | nil=>simp at hk
    | cons F w=>
      cases cs with
      | nil=>simp at hc
      | cons q qs=>
        cases bs' with
        | nil=>simp at hb
        | cons p ps=>
          rcases q with ⟨I,J⟩
          rcases p with ⟨B,C⟩
          have hn':ps≠actualOldRatioInsertUnitBasis432 k C (ps.eraseIdx k):=by
            intro h
            apply hn
            simp [actualOldRatioInsertUnitBasis432,h]
          simp only [actualOldRatioInsertUnitRole432,actualOldRatioInsertUnitExternal432,
            actualOldInheritedChosenProvenance432]
          by_cases hpart:Disjoint I J∧I∪J=S
          · rw [if_pos hpart,ih w (by simpa using hk) J qs (by simpa using hc) C ps
              (by simpa using hb) hn']
            simp
          · simp [hpart]

end
end Step17Source.Occupied.Marked
