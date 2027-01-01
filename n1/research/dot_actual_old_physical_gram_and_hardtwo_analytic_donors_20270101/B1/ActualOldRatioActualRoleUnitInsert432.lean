import ActualOldRatioOptionalUnitProvenanceInsert432

/-! Literal current optional scalar role is one inserted
unit after Weight owns its actual Mayer value. Exact old role
list insertion and map equality provide hUnit for every
chosen branch, and hBank on the genuine canonical branch when
all true old role entries agree. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N:ℕ+}{G E K Optional Mark:Type}
  [Fintype G][DecidableEq G][Fintype E][Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
variable (D SLog:PathMatrix G G)(mult:ActualStageExponentKey D SLog E→ℕ)
local notation "Prior"=>ActualOldChronologicalInheritedBank432 (N:=N)(E:=E)(S:=Optional)(K:=K)
    (Mark:=Mark)(mult:=fun e=>mult (.inl e))
local notation "Role"=>ActualOldComponentInheritedRole432 D SLog mult
local notation "Bank"=>Finset Mark→OldInheritedExt432 N.val

def actualOldRatioInsertRoleLabel432(u:Optional):ℕ→List Role→List Role
  | 0,L=>.inr (.inl u)::L
  | _+1,[]=>[.inr (.inl u)]
  | k+1,r::L=>r::actualOldRatioInsertRoleLabel432 u k L

theorem actualOldRatioInsertRoleLabelLength432(u:Optional)(k:ℕ)(roles:List Role)
    (hk:k≤roles.length):
    (actualOldRatioInsertRoleLabel432 D SLog mult u k roles).length=roles.length+1:=by
  induction k generalizing roles with
  | zero=>rfl
  | succ k ih=>
    cases roles with
    | nil=>simp at hk
    | cons r rs=>simp [actualOldRatioInsertRoleLabel432,ih rs (by simpa using hk)]

theorem actualOldRatioInsertRoleLabelBank432(T:Prior)(u:Optional)(k:ℕ)(roles:List Role)
    (hu:actualOldLaterPhysicalRoleEntry432 D SLog mult T (.inr (.inl u))=
      actualOldRatioOptionalUnitBank432):
    (actualOldRatioInsertRoleLabel432 D SLog mult u k roles).map
       (actualOldLaterPhysicalRoleEntry432 D SLog mult T)=
      actualOldRatioInsertUnitRole432 k
       (roles.map (actualOldLaterPhysicalRoleEntry432 D SLog mult T)):=by
  induction k generalizing roles with
  | zero=>simp [actualOldRatioInsertRoleLabel432,actualOldRatioInsertUnitRole432,hu]
  | succ k ih=>
    cases roles with
    | nil=>simp [actualOldRatioInsertRoleLabel432,actualOldRatioInsertUnitRole432,hu]
    | cons r rs=>simp [actualOldRatioInsertRoleLabel432,actualOldRatioInsertUnitRole432,ih]

/-- The actual longer branch Prior with current optional unit
gives this identity even on a numerically incompatible branch. -/
theorem actualOldRatioInsertCurrentUnitPrior432(T:Prior)(u:Optional)(k:ℕ)(roles:List Role):
    (actualOldRatioInsertRoleLabel432 D SLog mult u k roles).map
      (actualOldLaterPhysicalRoleEntry432 D SLog mult (actualOldCurrentOptionalUnitPrior432 D SLog mult T))=
      actualOldRatioInsertUnitRole432 k
        (roles.map (actualOldLaterPhysicalRoleEntry432 D SLog mult (actualOldCurrentOptionalUnitPrior432 D SLog mult T))):=
  actualOldRatioInsertRoleLabelBank432 D SLog mult _ u k roles
    (actualOldRatioCurrentOptionalUnitBankEq432 D SLog mult T u)

/-- Actual canonical branch old role read equality is enough;
no whole prior bank equality for unused roles or different
branches. -/
theorem actualOldRatioInsertRoleCanonicalBank432(T T':Prior)(u:Optional)(k:ℕ)(roles:List Role)
    (hRead:∀r∈roles,
      actualOldLaterPhysicalRoleEntry432 D SLog mult (actualOldCurrentOptionalUnitPrior432 D SLog mult T') r=
        actualOldLaterPhysicalRoleEntry432 D SLog mult (actualOldCurrentOptionalUnitPrior432 D SLog mult T) r):
    (actualOldRatioInsertRoleLabel432 D SLog mult u k roles).map
      (actualOldLaterPhysicalRoleEntry432 D SLog mult (actualOldCurrentOptionalUnitPrior432 D SLog mult T'))=
      actualOldRatioInsertUnitRole432 k
        (roles.map (actualOldLaterPhysicalRoleEntry432 D SLog mult (actualOldCurrentOptionalUnitPrior432 D SLog mult T))):=by
  rw [actualOldRatioInsertCurrentUnitPrior432]
  congr 1
  exact List.map_congr_left hRead

end
end Step17Source.Occupied.Marked
