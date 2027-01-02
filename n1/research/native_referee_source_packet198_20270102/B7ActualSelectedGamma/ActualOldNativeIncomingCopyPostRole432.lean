import ActualOldNativeIncomingCopyKey432
import ActualOldNativePostAttachRoleCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
variable {n m:ℕ}[NeZero n][NeZero m]{G:Type}
variable [Fintype G][DecidableEq G]
variable (D SLog:PathMatrix G G)
local instance b7CopyGraphKeyFintype:Fintype (ActualPostGraphKey D):=by
  letI:∀p q:G,Fintype (D.Path p q):=D.finite
  infer_instance
local instance b7CopyClosedKeyFintype:Fintype (ActualClosedScalarKey SLog):=by
  letI:∀p:G,Fintype (SLog.Path p p):=fun p=>SLog.finite p p
  infer_instance
local instance b7CopyGraphKeyDecEq:DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance b7CopyClosedKeyDecEq:DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable {Old Seed K Optional:Type}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (mult:ActualStageExponentKey D SLog Old→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)

def actualOldNativeIncomingPostLabelRole432(e:ActualStageExponentKey D SLog Old):
    Option (ActualPostGraphKey D⊕ActualClosedScalarKey SLog):=
  match e with
  | .inl _=>none
  | .inr r=>some r

theorem actualOldNativeIncomingCopyPostRole432
    (e:ActualStageExponentKey D SLog Old)(i:Fin (mult e)):
    actualOldNativePostRoleOfKey432 D SLog mult Bset Kset O
      (actualOldNativeIncomingCopyKey432 mult Bset Kset O e i)=
      actualOldNativeIncomingPostLabelRole432 D SLog e:=by
  cases e with
  | inl e=>rfl
  | inr r=>cases r <;> rfl

theorem actualOldNativeIncomingCopySamePostRole432
    (e:ActualStageExponentKey D SLog Old)(i j:Fin (mult e)):
    actualOldNativePostRoleOfKey432 D SLog mult Bset Kset O
      (actualOldNativeIncomingCopyKey432 mult Bset Kset O e i)=
    actualOldNativePostRoleOfKey432 D SLog mult Bset Kset O
      (actualOldNativeIncomingCopyKey432 mult Bset Kset O e j):=
  (actualOldNativeIncomingCopyPostRole432 D SLog mult Bset Kset O e i).trans
    (actualOldNativeIncomingCopyPostRole432 D SLog mult Bset Kset O e j).symm
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeIncomingCopyPostRole432
#print axioms Step17Source.Occupied.Marked.actualOldNativeIncomingCopySamePostRole432
