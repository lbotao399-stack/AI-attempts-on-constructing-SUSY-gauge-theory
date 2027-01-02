import ActualOldProvenanceRegisteredBranchFromReads432
import ActualExplicitGlobalSlotIncidenceJan02

/-! Actual physical Wick assignment labels with original endpoint
coordinates, not global numerical Fin word indices. Restriction
to a true component preserves every actual path label and gives
the exact local physical source when numeric indices are reassembled.
Source-only native. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {K Out:Type}{n:ℕ}
variable (key:Fin n↪K)(OP:PathMatrix K Out)(CP:PathMatrix K K)
abbrev ActualExplicitAbsoluteChoiceJan02(i:K):Type:=
  (Σo:Out,OP.Path i o) ⊕ ((Σj:K,CP.Path i j)⊕Unit)
variable (d:ActualPhysicalAssignment key OP CP)

def actualExplicitAbsoluteChoiceJan02(i:Fin n):
    ActualExplicitAbsoluteChoiceJan02 OP CP (key i):=
  match d i with
  | .inl p=>.inl p
  | .inr (.inl p)=>.inr (.inl ⟨key p.1,p.2⟩)
  | .inr (.inr u)=>.inr (.inr u)

abbrev ActualExplicitAbsoluteSlotLabelJan02:Type:=
  Σi:K,ActualExplicitAbsoluteChoiceJan02 OP CP i

def actualExplicitAbsoluteSlotLabelJan02(i:Fin n):
    ActualExplicitAbsoluteSlotLabelJan02 OP CP:=
  ⟨key i,actualExplicitAbsoluteChoiceJan02 key OP CP d i⟩

/-- Preserve the original order, but membership is actual
owner of the INPUT slot. Literal send path's target remains
its original physical signed, list-tagged target coordinate. -/
variable {Γ:Type}(component:Fin n→Γ)
def actualExplicitAbsoluteLocalAssignmentJan02(c:Γ):
    List (ActualExplicitAbsoluteSlotLabelJan02 OP CP):=by
  classical
  exact ((List.finRange n).filter (fun i=>component i=c)).map
    (actualExplicitAbsoluteSlotLabelJan02 key OP CP d)

/-- Input physical coordinate is injective even if all path
values coincide. Each original slot has its literal unique label. -/
theorem actualExplicitAbsoluteSlotLabelInputInjJan02(i j:Fin n)
    (h:actualExplicitAbsoluteSlotLabelJan02 key OP CP d i=
      actualExplicitAbsoluteSlotLabelJan02 key OP CP d j):i=j:=
  key.injective (congrArg Sigma.fst h)

/-- The literal same full assignment key is recovered at physical
send target: the embedding's inverse is unique. This is the
essential no outside-coordinate ordinal dependence. -/
theorem actualExplicitAbsoluteSendTargetUniqueJan02(i j:Fin n)(p:CP.Path (key i) (key j))
    (j':Fin n)(p':CP.Path (key i) (key j'))
    (h:(⟨key j,p⟩:Σk:K,CP.Path (key i) k)=⟨key j',p'⟩):j=j':=
  key.injective (congrArg Sigma.fst h)

end
end Step17Source.Occupied.Marked
