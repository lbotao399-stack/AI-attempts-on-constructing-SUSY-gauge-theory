import ActualOldCurrentReadPacketWindowCore432
import ActualOldNativeSelectedPostRoleCore432
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
open XuGap XuGap.ActualFiniteSU2OverlapU01
noncomputable section
set_option maxHeartbeats 200000
variable {n m:ℕ}[NeZero n][NeZero m]{G:Type}
variable (D SLog:PathMatrix G G)
variable (rD:∀i j,D.Path i j→List (ActualOldPhysicalRead432 n m))(rS:∀i j,SLog.Path i j→List (ActualOldPhysicalRead432 n m))
variable (regG:ActualPostGraphKey D→List (ActualOldPhysicalRead432 n m))(regS:ActualClosedScalarKey SLog→List (ActualOldPhysicalRead432 n m))
def actualOldNativePostNumericTokensOfRole432(k : Option (ActualPostGraphKey D ⊕ ActualClosedScalarKey SLog)):List (ActualOldPhysicalRead432 n m):=
  match k with
  | some (.inl p)=>rD p.1 p.2.1 p.2.2
  | some (.inr p)=>rS p.1 p.1 p.2
  | none=>[]
def actualOldNativePostTokensOfRole432(k : Option (ActualPostGraphKey D ⊕ ActualClosedScalarKey SLog)):List (ActualOldPhysicalRead432 n m):=
  match k with
  | some (.inl p)=>regG p++rD p.1 p.2.1 p.2.2
  | some (.inr p)=>regS p++rS p.1 p.1 p.2
  | none=>[]
def actualOldNativePostAttachTokensOfRole432(base:List (ActualOldPhysicalRead432 n m))(k : Option (ActualPostGraphKey D ⊕ ActualClosedScalarKey SLog)):List (ActualOldPhysicalRead432 n m):=
  base++actualOldNativePostTokensOfRole432 D SLog rD rS regG regS k

theorem actualOldNativePostAttachNumericTokenMemOfRole432(base:List (ActualOldPhysicalRead432 n m))(k : Option (ActualPostGraphKey D ⊕ ActualClosedScalarKey SLog))(q : ActualOldPhysicalRead432 n m)
    (hq:q∈actualOldNativePostNumericTokensOfRole432 D SLog rD rS k):
    q∈actualOldNativePostAttachTokensOfRole432 D SLog rD rS regG regS base k:=by
  cases k with
  | none=>simp [actualOldNativePostNumericTokensOfRole432] at hq
  | some p=>
    cases p with
    | inl p=>
      exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hq)))
    | inr p=>
      exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hq)))

variable {I:Type}[Fintype I][DecidableEq I]
variable (packetG:ActualPostGraphKey D→ActualOldCurrentReadPacket432 n m I)(packetS:ActualClosedScalarKey SLog→ActualOldCurrentReadPacket432 n m I)
variable (sclHeld:ActualClosedScalarKey SLog→Finset (Link m))
def actualOldNativePostPacketOfRole432(k : Option (ActualPostGraphKey D ⊕ ActualClosedScalarKey SLog)):ActualOldCurrentReadPacket432 n m I:=
  match k with
  | some (.inl p)=>packetG p
  | some (.inr p)=>actualOldCurrentReadPacketUnion432 (packetS p) ({held:=sclHeld p}:ActualOldCurrentReadPacket432 n m I)
  | none=>{raw:=∅}
def actualOldNativePostAttachPacketOfRole432(base : ActualOldCurrentReadPacket432 n m I)(k : Option (ActualPostGraphKey D ⊕ ActualClosedScalarKey SLog)):ActualOldCurrentReadPacket432 n m I:=
  actualOldCurrentReadPacketUnion432 base
    (actualOldNativePostPacketOfRole432 D SLog packetG packetS sclHeld k)

theorem actualOldNativePostAttachHeldScalarMemOfRole432(base : ActualOldCurrentReadPacket432 n m I)(p:ActualClosedScalarKey SLog):
    sclHeld p⊆(actualOldNativePostAttachPacketOfRole432 D SLog packetG packetS sclHeld base (some (.inr p))).held:=by
  intro e he
  exact Finset.mem_union_right _ (Finset.mem_union_right _ he)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePostAttachNumericTokenMemOfRole432
#print axioms Step17Source.Occupied.Marked.actualOldNativePostAttachHeldScalarMemOfRole432
