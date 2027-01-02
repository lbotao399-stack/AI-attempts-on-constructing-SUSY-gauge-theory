import ActualOldNativeIncomingCopyPostRole432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
variable {n m:ℕ}[NeZero n][NeZero m]{G:Type}
variable (D SLog:PathMatrix G G)
variable (rD:∀i j,D.Path i j→List (ActualOldPhysicalRead432 n m))
variable (rS:∀i j,SLog.Path i j→List (ActualOldPhysicalRead432 n m))
variable (regG:ActualPostGraphKey D→List (ActualOldPhysicalRead432 n m))
variable (regS:ActualClosedScalarKey SLog→List (ActualOldPhysicalRead432 n m))

theorem actualOldNativePostGraphRegMemOfRole432
    (base:List (ActualOldPhysicalRead432 n m))
    (k:Option (ActualPostGraphKey D⊕ActualClosedScalarKey SLog))
    (p:ActualPostGraphKey D)(hk:k=some (.inl p))
    (q:ActualOldPhysicalRead432 n m)(hq:q∈regG p):
    q∈actualOldNativePostAttachTokensOfRole432 D SLog rD rS regG regS base k:=by
  rw [hk]
  exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hq)))

theorem actualOldNativePostScalarRegMemOfRole432
    (base:List (ActualOldPhysicalRead432 n m))
    (k:Option (ActualPostGraphKey D⊕ActualClosedScalarKey SLog))
    (p:ActualClosedScalarKey SLog)(hk:k=some (.inr p))
    (q:ActualOldPhysicalRead432 n m)(hq:q∈regS p):
    q∈actualOldNativePostAttachTokensOfRole432 D SLog rD rS regG regS base k:=by
  rw [hk]
  exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hq)))

variable [Fintype G][DecidableEq G]
local instance b7PostCompleteGraphKeyFintype:Fintype (ActualPostGraphKey D):=by
  letI:∀p q:G,Fintype (D.Path p q):=D.finite
  infer_instance
local instance b7PostCompleteClosedKeyFintype:Fintype (ActualClosedScalarKey SLog):=by
  letI:∀p:G,Fintype (SLog.Path p p):=fun p=>SLog.finite p p
  infer_instance
local instance b7PostCompleteGraphKeyDecEq:DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance b7PostCompleteClosedKeyDecEq:DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable {Old Seed K Optional:Type}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (mult:ActualStageExponentKey D SLog Old→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O

def actualOldNativeSelectedPostCompleteTokens432
    (base:ActualSelectedGasKey Bank→List (ActualOldPhysicalRead432 n m))
    (i:ActualSelectedGasKey Bank):List (ActualOldPhysicalRead432 n m):=
  actualOldNativePostAttachTokensOfRole432 D SLog rD rS regG regS (base i)
    (actualOldNativePostRoleOfKey432 D SLog mult Bset Kset O i)

def actualOldNativeSelectedPostCompleteNumericMem432
    (base:ActualSelectedGasKey Bank→List (ActualOldPhysicalRead432 n m))
    (i:ActualSelectedGasKey Bank):=
  actualOldNativePostAttachNumericTokenMemOfRole432 D SLog rD rS regG regS (base i)
    (actualOldNativePostRoleOfKey432 D SLog mult Bset Kset O i)

def actualOldNativeSelectedPostCompleteGraphRegMem432
    (base:ActualSelectedGasKey Bank→List (ActualOldPhysicalRead432 n m))
    (p:ActualPostGraphKey D)(j:Fin (mult (.inr (.inl p)))):=
  let i:=actualOldNativeIncomingCopyKey432 mult Bset Kset O (.inr (.inl p)) j
  actualOldNativePostGraphRegMemOfRole432 D SLog rD rS regG regS (base i)
    (actualOldNativePostRoleOfKey432 D SLog mult Bset Kset O i) p
    (actualOldNativeIncomingCopyPostRole432 D SLog mult Bset Kset O (.inr (.inl p)) j)

def actualOldNativeSelectedPostCompleteScalarRegMem432
    (base:ActualSelectedGasKey Bank→List (ActualOldPhysicalRead432 n m))
    (p:ActualClosedScalarKey SLog)(j:Fin (mult (.inr (.inr p)))):=
  let i:=actualOldNativeIncomingCopyKey432 mult Bset Kset O (.inr (.inr p)) j
  actualOldNativePostScalarRegMemOfRole432 D SLog rD rS regG regS (base i)
    (actualOldNativePostRoleOfKey432 D SLog mult Bset Kset O i) p
    (actualOldNativeIncomingCopyPostRole432 D SLog mult Bset Kset O (.inr (.inr p)) j)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePostGraphRegMemOfRole432
#print axioms Step17Source.Occupied.Marked.actualOldNativePostScalarRegMemOfRole432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedPostCompleteTokens432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedPostCompleteNumericMem432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedPostCompleteGraphRegMem432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedPostCompleteScalarRegMem432
