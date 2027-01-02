import ActualOldProvenanceRegisteredBranchFromReads432
import ActualExplicitGlobalSlotIncidenceJan02
import ActualPhysicalSelectedFiberAssignmentJan02

/-! Actual physical Wick assignment labels with original endpoint
coordinates, not global numerical Fin word indices. Restriction
to a true component preserves every actual path label and gives
the exact local physical source when numeric indices are reassembled.
Source-only native. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851 XuGap.MagneticGrid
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

/-- The actual generated open/send/accept decoration has a
physical absolute form. This forgets only the numbered target
index, keeping its true signed/list-tagged physical input. -/
def actualExplicitPhysicalDecorationMapJan02
    (u:ActualJoinedDecoration432 (Fin n)):ActualJoinedDecoration432 K:=
  match u with
  | .openSlot=>.openSlot
  | .send j=>.send (key j)
  | .accept=>.accept

def actualExplicitAbsoluteDecorationJan02(v:ActualExplicitAbsoluteSlotLabelJan02 OP CP):
    ActualJoinedDecoration432 K:=
  match v.2 with
  | .inl _=>.openSlot
  | .inr (.inl p)=>.send p.1
  | .inr (.inr _)=>.accept

theorem actualExplicitAbsoluteDecorationExactJan02(i:Fin n):
    actualExplicitAbsoluteDecorationJan02 OP CP (actualExplicitAbsoluteSlotLabelJan02 key OP CP d i)=
      actualExplicitPhysicalDecorationMapJan02 key (generatedSlotDecoration i (d i)):=by
  rcases h:d i with p|⟨p|q⟩ <;>
    simp [actualExplicitAbsoluteDecorationJan02,actualExplicitAbsoluteSlotLabelJan02,
      actualExplicitAbsoluteChoiceJan02,actualExplicitPhysicalDecorationMapJan02,
      generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851,h]

theorem actualExplicitPhysicalDecorationMapInjectiveJan02:
    Function.Injective (actualExplicitPhysicalDecorationMapJan02 key):=by
  intro a b h
  cases a <;> cases b <;> simp_all [actualExplicitPhysicalDecorationMapJan02,key.injective.eq_iff]

theorem actualExplicitPhysicalDecorationMapSendJan02
    (u:ActualJoinedDecoration432 (Fin n))(j:K)
    (h:actualExplicitPhysicalDecorationMapJan02 key u=.send j):
    ∃l:Fin n,u=.send l∧key l=j:=by
  cases u with
  | openSlot=>simp [actualExplicitPhysicalDecorationMapJan02] at h
  | accept=>simp [actualExplicitPhysicalDecorationMapJan02] at h
  | send l=>exact ⟨l,rfl,by simpa [actualExplicitPhysicalDecorationMapJan02] using h⟩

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

/-- For the SAME local ordered physical key, absolute physical
labels determine the exact dependent numbered assignment.
This is the actual path index injection, not equality of
numerical kernel matrix entries. -/
theorem actualExplicitAbsoluteChoicesInjectiveJan02
    (d d':ActualPhysicalAssignment key OP CP)
    (h:∀i,actualExplicitAbsoluteChoiceJan02 key OP CP d i=
      actualExplicitAbsoluteChoiceJan02 key OP CP d' i):d=d':=by
  funext i
  have hi:=h i
  rcases hd:d i with p|⟨⟨j,p⟩|u⟩ <;>
    rcases hd':d' i with q|⟨⟨k,q⟩|v⟩ <;>
      simp only [actualExplicitAbsoluteChoiceJan02,hd,hd',Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at hi ⊢
  · exact hi
  · obtain ⟨hkey,hpath⟩:=Sigma.mk.inj_iff.mp hi
    have hjk:=key.injective hkey
    subst k
    exact Sigma.mk.inj_iff.mpr ⟨rfl,hpath⟩
  · exact hi

/-- Exact restriction preserves the absolute choice label,
including the original dependent target Path atom. Only the
Fin target index changes along the genuine fiber embedding. -/
variable {m:ℕ}(e:Fin m↪Fin n)
variable [Fintype K][Fintype Out][LinearOrder Out]
theorem actualExplicitAbsoluteFiberRestrictionJan02
    (closed:actualSelectedFiberClosedJan02 key e OP CP d)(u:Fin m):
    actualExplicitAbsoluteChoiceJan02 (e.trans key) OP CP
      (actualSelectedFiberRestrictionJan02 key e OP CP d closed) u=
      actualExplicitAbsoluteChoiceJan02 key OP CP d (e u):=by
  have h:=actualSelectedFiberRestriction_roundtripJan02 key e OP CP d closed u
  rcases hv:actualSelectedFiberRestrictionJan02 key e OP CP d closed u with p|⟨⟨j,p⟩|v⟩
  · simp only [actualSelectedFiberLiftChoiceJan02,hv] at h
    rw [←h]
    simp [actualExplicitAbsoluteChoiceJan02,hv]
  · simp only [actualSelectedFiberLiftChoiceJan02,hv] at h
    rw [←h]
    simp [actualExplicitAbsoluteChoiceJan02,hv]
  · simp only [actualSelectedFiberLiftChoiceJan02,hv] at h
    rw [←h]
    simp [actualExplicitAbsoluteChoiceJan02,hv]


/-- Same tag-labelled local coordinate roster, reconstructed by
actual physical input keys rather than an outside global Fin.
The local canonical list is fixed by its own two sorted bases. -/
def actualExplicitAbsoluteIncomingSetJan02 {F Out:Type}
    [DecidableEq (SignedSlot F)]
    (O:PathMatrix (ActualSlots F) Out)(P:PathMatrix (ActualSlots F) (ActualSlots F))
    (labels:List (ActualExplicitAbsoluteSlotLabelJan02 O P)):
    Finset (SignedSlot F):=
  (labels.filterMap (fun a=>match a.1 with
    | .inr (.inl b)=>some b
    | _=>none)).toFinset

def actualExplicitAbsoluteComparisonSetJan02 {F Out:Type}
    [DecidableEq (SignedSlot F)]
    (O:PathMatrix (ActualSlots F) Out)(P:PathMatrix (ActualSlots F) (ActualSlots F))
    (labels:List (ActualExplicitAbsoluteSlotLabelJan02 O P)):
    Finset (SignedSlot F):=
  (labels.filterMap (fun a=>match a.1 with
    | .inr (.inr b)=>some b
    | _=>none)).toFinset

end
end Step17Source.Occupied.Marked
