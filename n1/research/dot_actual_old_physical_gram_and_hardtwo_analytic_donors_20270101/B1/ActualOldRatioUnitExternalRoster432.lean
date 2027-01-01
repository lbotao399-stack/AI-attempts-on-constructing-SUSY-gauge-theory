import ActualOldRatioUnitProvenanceOutsideZero432

/-! Same exact unit criterion on the original chosen external
split list, including all actual external subsets. Outside the
unique empty-first canonical insertion image the chosen inherited
provenance vanishes for every actual basis list. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
local notation "Bank"=>Finset Mark→OldInheritedExt432 N.val
local notation "Split"=>Finset Mark×Finset Mark

theorem actualOldRatioUnitExternalInsertLength432(k:ℕ)(S:Finset Mark)
    (cs:List Split)(hk:k≤cs.length):
    (actualOldRatioInsertUnitExternal432 k S cs).length=cs.length+1:=by
  induction k generalizing S cs with
  | zero=>rfl
  | succ k ih=>
    cases cs with
    | nil=>simp at hk
    | cons q qs=>
      rcases q with ⟨I,J⟩
      simp only [actualOldRatioInsertUnitExternal432,List.length_cons]
      rw [ih J qs (by simpa using hk)]

theorem actualOldRatioUnitExternalEraseInserted432(k:ℕ)(S:Finset Mark)
    (cs:List Split)(hk:k≤cs.length):
    (actualOldRatioInsertUnitExternal432 k S cs).eraseIdx k=cs:=by
  induction k generalizing S cs with
  | zero=>rfl
  | succ k ih=>
    cases cs with
    | nil=>simp at hk
    | cons q qs=>
      rcases q with ⟨I,J⟩
      simp [actualOldRatioInsertUnitExternal432,ih J qs (by simpa using hk)]

theorem actualOldRatioUnitExternalOutsideZero432
    (odd:Mark→Bool)(w:List Bank)(k:ℕ)(hk:k≤w.length)
    (S:Finset Mark)(cs':List Split)(hc:cs'.length=w.length+1)
    (A:Basis)(bs':List(Basis×Basis))(hb:bs'.length=w.length+1)
    (hn:cs'≠actualOldRatioInsertUnitExternal432 k S (cs'.eraseIdx k)):
    actualOldInheritedChosenProvenance432 odd
      (actualOldRatioInsertUnitRole432 k w) S cs' A bs'=0:=by
  induction k generalizing w S cs' A bs' with
  | zero=>
    cases cs' with
    | nil=>simp at hc
    | cons q qs=>
      cases bs' with
      | nil=>simp at hb
      | cons p ps=>
        rcases q with ⟨I,J⟩
        rcases p with ⟨B,C⟩
        have hbad:¬(I=∅∧J=S):=by
          rintro ⟨rfl,rfl⟩
          exact hn rfl
        simp [actualOldRatioInsertUnitRole432,actualOldRatioOptionalUnitConsProvenance432,hbad]
  | succ k ih=>
    cases w with
    | nil=>simp at hk
    | cons F w=>
      cases cs' with
      | nil=>simp at hc
      | cons q qs=>
        cases bs' with
        | nil=>simp at hb
        | cons p ps=>
          rcases q with ⟨I,J⟩
          rcases p with ⟨B,C⟩
          have hn':qs≠actualOldRatioInsertUnitExternal432 k J (qs.eraseIdx k):=by
            intro h
            apply hn
            simp [actualOldRatioInsertUnitExternal432,h]
          simp only [actualOldRatioInsertUnitRole432,actualOldInheritedChosenProvenance432]
          by_cases hpart:Disjoint I J∧I∪J=S
          · rw [if_pos hpart,ih w (by simpa using hk) J qs (by simpa using hc) C ps
              (by simpa using hb) hn']
            simp
          · simp [hpart]

end
end Step17Source.Occupied.Marked
