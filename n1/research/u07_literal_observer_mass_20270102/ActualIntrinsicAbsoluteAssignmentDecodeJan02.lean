import ActualExplicitCanonicalLocalFiberJan02

/-! Direct intrinsic actual absolute O/C decoder. The
input is the complete physical labelled component, not
a global physical assignment or any outside witness.
The same unchanged dependent Path atom is recast only
along equality of its physical input/target endpoints. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (Slot M.val)][LinearOrder (SignedSlot (Slot M.val))]
local notation "Bs"=>Finset (SignedSlot (Slot N.val))
local notation "K0"=>ActualSlots (Slot N.val)
variable (W:ActualOldResolvedWick432 N M Read)
local notation "OP"=>(actualOldResolvedOpen432 N M W).bank
local notation "CP"=>(actualOldResolvedPair432 N M W).bank
local notation "Label"=>ActualExplicitAbsoluteSlotLabelJan02 OP CP
variable (labels:List Label)
local notation "Al"=>actualExplicitAbsoluteIncomingSetJan02 OP CP labels
local notation "Cl"=>actualExplicitAbsoluteComparisonSetJan02 OP CP labels
local notation "LKey"=>actualOldLaterInheritedThreeListKey432 Al Cl
variable (hRaw:∀p∈labels,∃s,(p.1=.inr (.inl s))∨p.1=.inr (.inr s))
variable (hSend:∀p∈labels,∀j q,p.2=.inr (.inl ⟨j,q⟩)→
  ∃v∈labels,v.1=j)

/-- Actual unique labelled input slot obtained from the
canonical local two-list word, not a numbered global key. -/
def actualIntrinsicAbsoluteLabelAtJan02(i:Fin _):Label:=
  Classical.choose ((actualExplicitCanonicalLocalKeyRangeJan02 W labels hRaw (LKey i)).mp ⟨i,rfl⟩)

theorem actualIntrinsicAbsoluteLabelAt_specJan02(i:Fin _):
    actualIntrinsicAbsoluteLabelAtJan02 W labels hRaw i∈labels∧
    (actualIntrinsicAbsoluteLabelAtJan02 W labels hRaw i).1=LKey i:=
  Classical.choose_spec ((actualExplicitCanonicalLocalKeyRangeJan02 W labels hRaw (LKey i)).mp ⟨i,rfl⟩)

/-- Local choice at the literal actual physical input.
No raw slot and no phantom target: complete selected
owner/target joins impose hSend on this very list. -/
def actualIntrinsicAbsoluteChoiceAtJan02(i:Fin _):
    ActualExplicitAbsoluteChoiceJan02 OP CP (LKey i):=
  (actualIntrinsicAbsoluteLabelAt_specJan02 W labels hRaw i).2 ▸
    (actualIntrinsicAbsoluteLabelAtJan02 W labels hRaw i).2

theorem actualIntrinsicAbsoluteChoiceSendRangeJan02(i:Fin _)(j:K0)
    (q:CP.Path (LKey i) j)
    (h:actualIntrinsicAbsoluteChoiceAtJan02 W labels hRaw i=.inr (.inl ⟨j,q⟩)):
    j∈Set.range LKey:=by
  let l:=actualIntrinsicAbsoluteLabelAtJan02 W labels hRaw i
  have hl:l∈labels:= (actualIntrinsicAbsoluteLabelAt_specJan02 W labels hRaw i).1
  have he:l.1=LKey i:=(actualIntrinsicAbsoluteLabelAt_specJan02 W labels hRaw i).2
  have hs:∃q':CP.Path l.1 j,l.2=.inr (.inl ⟨j,q'⟩):=by
    unfold actualIntrinsicAbsoluteChoiceAtJan02 at h
    change he ▸ l.2=.inr (.inl ⟨j,q⟩) at h
    -- Recast the original source endpoint only.
    exact ⟨he.symm ▸ q,by cases he;exact h⟩
  obtain ⟨q',hq⟩:=hs
  exact (actualExplicitCanonicalLocalKeyRangeJan02 W labels hRaw j).mpr
    (hSend l hl j q' hq)

/-- Exact finite actual local assignment on the original
canonical two-list key. The dependent send target inverse
exists by actual same-list closure and is injectively unique. -/
def actualIntrinsicAbsoluteAssignmentJan02:
    ActualOldLaterInheritedWickAssignment432 W Al Cl:=by
  intro i
  match h:actualIntrinsicAbsoluteChoiceAtJan02 W labels hRaw i with
  | .inl p=>exact .inl p
  | .inr (.inr u)=>exact .inr (.inr u)
  | .inr (.inl ⟨j,q⟩)=>
      have hj:=actualIntrinsicAbsoluteChoiceSendRangeJan02 W labels hRaw hSend i j q h
      let k:=Classical.choose hj
      have hk:LKey k=j:=Classical.choose_spec hj
      exact .inr (.inl ⟨k,hk.symm ▸ q⟩)

/-- Exact physical source atom roundtrip; target inverse is
chosen only on the genuine local key range, hence the recast
returns the original dependent path and not a replacement. -/
theorem actualIntrinsicAbsoluteAssignment_choiceJan02(i:Fin _):
    actualExplicitAbsoluteChoiceJan02 LKey OP CP
      (actualIntrinsicAbsoluteAssignmentJan02 W labels hRaw hSend) i=
    actualIntrinsicAbsoluteChoiceAtJan02 W labels hRaw i:=by
  unfold actualIntrinsicAbsoluteAssignmentJan02
  split
  · rfl
  · rfl
  · rename_i j q h
    have hj:=actualIntrinsicAbsoluteChoiceSendRangeJan02 W labels hRaw hSend i j q h
    have hk:=Classical.choose_spec hj
    simp only [actualExplicitAbsoluteChoiceJan02]
    apply congrArg (fun p=>Sum.inr (Sum.inl p))
    exact Sigma.ext hk (by cases hk;rfl)

/-- The selected physical slot label is recovered exactly. -/
theorem actualIntrinsicAbsoluteAssignment_labelJan02(i:Fin _):
    actualExplicitAbsoluteSlotLabelJan02 LKey OP CP
      (actualIntrinsicAbsoluteAssignmentJan02 W labels hRaw hSend) i=
    actualIntrinsicAbsoluteLabelAtJan02 W labels hRaw i:=by
  unfold actualExplicitAbsoluteSlotLabelJan02
  rw [actualIntrinsicAbsoluteAssignment_choiceJan02]
  have h:=(actualIntrinsicAbsoluteLabelAt_specJan02 W labels hRaw i).2
  apply Sigma.ext h.symm
  unfold actualIntrinsicAbsoluteChoiceAtJan02
  cases h
  rfl

/-- Input keys may occur only once in the complete actual
assigned roster (even if two numerical path values coincide).
The matching/order validity is a separate exact original
record check in the local source decoder. -/
def actualIntrinsicAbsoluteInputLegalJan02:Prop:=
  (labels.map Sigma.fst).Nodup

end
end Step17Source.Occupied.Marked
