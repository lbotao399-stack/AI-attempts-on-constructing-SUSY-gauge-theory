import ActualOldRatioInheritedRoleLiteralKeyMove432
import ActualOldRatioCanonicalProvenanceOwnerInsert432
import ActualOldProvenanceRegisteredBranchFromReads432

/-! The actual OLD signed slot's numbered physical gas key
is unchanged through one inserted ratio unit provenance.
Comparison owner is its original region receipt, not the
surviving coordinate used as a new independent key.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N:ℕ+}{G E K Optional Seed Ratio:Type}[Fintype G][DecidableEq G]
  [Fintype E][DecidableEq E][DecidableEq K][DecidableEq Optional]
  [DecidableEq Seed][DecidableEq Ratio]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
variable (D SLog:PathMatrix G G)
local instance:Fintype (ActualPostGraphKey D):=by
  letI:∀p q:G,Fintype (D.Path p q):=D.finite
  infer_instance
local instance:Fintype (ActualClosedScalarKey SLog):=by
  letI:∀p:G,Fintype (SLog.Path p p):=fun p=>SLog.finite p p
  infer_instance
local instance:DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance:DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (mult:ActualStageExponentKey D SLog E→ℕ)
local notation "Role"=>ActualOldComponentInheritedRole432 D SLog mult
local notation "Basis"=>Finset (SignedSlot (Slot N.val))

theorem actualOldRatioInsertedRoleOrdinalGet432(u:Optional)(roles:List Role)
    (k:ℕ)(hk:k≤roles.length)(i:Fin roles.length):
    (actualOldRatioInsertRoleLabel432 D SLog mult u k roles).get
      ⟨if i.val<k then i.val else i.val+1,by
        rw [actualOldRatioInsertRoleLabelLength432 D SLog mult u k roles hk];split <;> omega⟩=
      roles.get i:=by
  induction k generalizing roles i with
  | zero=>simp [actualOldRatioInsertRoleLabel432]
  | succ k ih=>
    cases roles with
    | nil=>exact Fin.elim0 i
    | cons r rs=>
      refine Fin.cases ?_ (fun j=>?_ ) i
      · simp [actualOldRatioInsertRoleLabel432]
      · simpa [actualOldRatioInsertRoleLabel432,Nat.succ_lt_succ_iff] using
          ih rs (by simpa using hk) j

variable (B:Finset Seed)(Ks:Finset K)(O:Finset Optional)(S:Finset Ratio)(ticket:Ratio↪Optional)
local notation "Base"=>actualOccupiedSelectedBank mult B Ks O
local notation "Full"=>actualOccupiedSelectedBank mult B Ks (O∪S.image ticket)
local notation "Old"=>ActualSelectedGasKey Base
local notation "Key"=>ActualSelectedGasKey Full
local notation "oldKey"=>actualOldRatioLiteralOldKey432 mult B Ks O S ticket
local notation "role"=>actualOldComponentInheritedRole432 D SLog mult B Ks O
local notation "role'"=>actualOldComponentInheritedRole432 D SLog mult B Ks (O∪S.image ticket)
variable (keys:List Old)(keys':List Key)
local notation "Roles"=>keys.filterMap role
local notation "Roles'"=>keys'.filterMap role'
variable (u:Optional)(k:ℕ)(hk:k≤Roles.length)
variable (hRoles:Roles'=actualOldRatioInsertRoleLabel432 D SLog mult u k Roles)
variable (A:Basis)(bs:List(Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)
variable (hlen:bs.length=Roles.length)
local notation "bs'"=>actualOldRatioInsertUnitBasis432 k A bs
local notation "hkb"=>hlen.symm ▸ hk

theorem actualOldRatioCanonicalOldSlotGasKeyMove432(a:↥A):
    let hv':actualOldValidBasisProvenance432 A bs':=
      (actualOldRatioValidBasisInsertIff432 A bs k hkb).mpr hv
    let hlen':bs'.length=Roles'.length:=by
      rw [hRoles,actualOldRatioInsertRoleLabelLength432 D SLog mult u k Roles hk,
        actualOldRatioUnitBasisInsertLength432 k A bs hkb,hlen]
    actualOldPregraphIndexedRoleGasKey432 D SLog mult B Ks (O∪S.image ticket) keys'
      (Fin.cast hlen' (actualOldProvenanceOwner432 A bs' hv' a))=
      oldKey (actualOldPregraphIndexedRoleGasKey432 D SLog mult B Ks O keys
        (Fin.cast hlen (actualOldProvenanceOwner432 A bs hv a))):=by
  intro hv' hlen'
  apply actualOldRatioIndexedOldRoleGasKey432 D SLog mult B Ks O S ticket keys keys'
  rw [actualOldRatioInsertedProvenanceOwner432 A bs k hkb hv a]
  let i:=Fin.cast hlen (actualOldProvenanceOwner432 A bs hv a)
  have h:=actualOldRatioInsertedRoleOrdinalGet432 D SLog mult u Roles k hk i
  simpa [hRoles,actualOldRatioInsertBasisOrdinal432,i] using h

end
end Step17Source.Occupied.Marked
