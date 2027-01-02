import ActualIntrinsicAbsoluteLabelRepresentationJan02
import ActualIntrinsicAbsoluteLabelTransportJan02

/-! Absolute assignment legality survives the literal original path
syntax transport. Only dependent path labels change; the original
incoming/comparison signed key order and every actual send/accept
decoration are identical. This proves reference leaf local matching
without an unrelated global or same-sector source witness. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.MagneticGrid
open XuGap.ActualWickGeneratedBase851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (Slot M.val)][LinearOrder (SignedSlot (Slot M.val))]
local notation "Bs"=>Finset (SignedSlot (Slot N.val))
local notation "K0"=>ActualSlots (Slot N.val)
variable (Wr Wa:ActualOldResolvedWick432 N M Read)
local notation "Or"=>(actualOldResolvedOpen432 N M Wr).bank
local notation "Cr"=>(actualOldResolvedPair432 N M Wr).bank
local notation "Oa"=>(actualOldResolvedOpen432 N M Wa).bank
local notation "Ca"=>(actualOldResolvedPair432 N M Wa).bank
variable (openIso:∀i o,Or.Path i o≃Oa.Path i o)
variable (pairIso:∀i j,Cr.Path i j≃Ca.Path i j)
local notation "transLabel"=>actualIntrinsicAbsoluteLabelTransportJan02 Or Oa Cr Ca openIso pairIso
local notation "LabelR"=>ActualExplicitAbsoluteSlotLabelJan02 Or Cr
local notation "LabelA"=>ActualExplicitAbsoluteSlotLabelJan02 Oa Ca
variable (labelsR:List LabelR)
local notation "labelsA"=>labelsR.map transLabel

theorem actualIntrinsicReferenceAssignmentRawJan02
    (hRaw:∀p∈labelsA,∃s,(p.1=.inr (.inl s))∨p.1=.inr (.inr s)):
    ∀p∈labelsR,∃s,(p.1=.inr (.inl s))∨p.1=.inr (.inr s):=by
  intro p hp
  exact hRaw (transLabel p) (List.mem_map.mpr ⟨p,hp,rfl⟩)

theorem actualIntrinsicReferenceAssignmentSendJan02
    (hSend:∀p∈labelsA,∀j q,p.2=.inr (.inl ⟨j,q⟩)→∃v∈labelsA,v.1=j):
    ∀p∈labelsR,∀j q,p.2=.inr (.inl ⟨j,q⟩)→∃v∈labelsR,v.1=j:=by
  intro p hp j q h
  have hp':transLabel p∈labelsA:=List.mem_map.mpr ⟨p,hp,rfl⟩
  have hs:(transLabel p).2=.inr (.inl ⟨j,pairIso p.1 j q⟩):=by
    unfold actualIntrinsicAbsoluteLabelTransportJan02
    simp [actualIntrinsicAbsoluteChoiceTransportJan02,h]
  obtain ⟨v,hv,he⟩:=hSend (transLabel p) hp' j _ hs
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hv
  exact ⟨u,hu,he⟩

theorem actualIntrinsicReferenceAssignmentUniqueJan02
    (hInput:(labelsA.map Sigma.fst).Nodup):
    (labelsR.map Sigma.fst).Nodup:=by
  simpa [List.map_map,Function.comp_def,actualIntrinsicAbsoluteLabelTransportJan02] using hInput

theorem actualIntrinsicReferenceIncomingSetEqJan02:
    actualExplicitAbsoluteIncomingSetJan02 Oa Ca labelsA=
      actualExplicitAbsoluteIncomingSetJan02 Or Cr labelsR:=by
  classical
  unfold actualExplicitAbsoluteIncomingSetJan02
  rw [List.filterMap_map]
  rfl

theorem actualIntrinsicReferenceComparisonSetEqJan02:
    actualExplicitAbsoluteComparisonSetJan02 Oa Ca labelsA=
      actualExplicitAbsoluteComparisonSetJan02 Or Cr labelsR:=by
  classical
  unfold actualExplicitAbsoluteComparisonSetJan02
  rw [List.filterMap_map]
  rfl

/-- A direct same-key label transport preserves every original
generated record match, regardless of the numerical path values. -/
theorem actualIntrinsicReferenceMatchFromSameKeysJan02(A C:Bs)
    (dR:ActualOldLaterInheritedWickAssignment432 Wr A C)
    (dA:ActualOldLaterInheritedWickAssignment432 Wa A C)
    (h:∀i,actualExplicitAbsoluteSlotLabelJan02 (actualOldLaterInheritedThreeListKey432 A C)
      Oa Ca dA i=transLabel
      (actualExplicitAbsoluteSlotLabelJan02 (actualOldLaterInheritedThreeListKey432 A C) Or Cr dR i))
    (hMatch:actualOldProvenancePhysicalMatch432 Wa A C dA):
    actualOldProvenancePhysicalMatch432 Wr A C dR:=by
  obtain ⟨t,ht,hm⟩:=hMatch
  refine ⟨t,ht,?_⟩
  intro i
  rw [hm i]
  have hd:=congrArg (actualExplicitAbsoluteDecorationJan02 Oa Ca) (h i)
  rw [actualIntrinsicAbsoluteDecorationReplayJan02,
    actualExplicitAbsoluteDecorationExactJan02,actualExplicitAbsoluteDecorationExactJan02] at hd
  exact actualExplicitPhysicalDecorationMapInjectiveJan02
    (actualOldLaterInheritedThreeListKey432 A C) hd

/-- Exact local source matching when both canonical key arrays are
known to agree, using full transported label uniqueness. The same
path atom comes from the actual literal old label, not the norm. -/
theorem actualIntrinsicReferenceMatchFromLabelsJan02
    (AR CR AA CA:Bs)(hA:AR=AA)(hC:CR=CA)
    (dr:ActualOldLaterInheritedWickAssignment432 Wr AR CR)
    (da:ActualOldLaterInheritedWickAssignment432 Wa AA CA)
    (hMemR:∀i,actualExplicitAbsoluteSlotLabelJan02 (actualOldLaterInheritedThreeListKey432 AR CR)
      Or Cr dr i∈labelsR)
    (hMemA:∀i,actualExplicitAbsoluteSlotLabelJan02 (actualOldLaterInheritedThreeListKey432 AA CA)
      Oa Ca da i∈labelsA)
    (hInput:(labelsA.map Sigma.fst).Nodup)
    (hMatch:actualOldProvenancePhysicalMatch432 Wa AA CA da):
    actualOldProvenancePhysicalMatch432 Wr AR CR dr:=by
  subst AA
  subst CA
  apply actualIntrinsicReferenceMatchFromSameKeysJan02 Wr Wa openIso pairIso AR CR dr da _ hMatch
  intro i
  apply List.inj_on_of_nodup_map hInput (hMemA i)
    (List.mem_map.mpr ⟨_,hMemR i,rfl⟩)
  rfl

/-- Actual successful transported local absolute assignment yields
the same hRaw/hSend/unique source and exact original generated match
on the fixed reference leaf. No primary region rank survives. -/
theorem actualIntrinsicReferenceAssignmentSourceFactsJan02
    (hRaw:∀p∈labelsA,∃s,(p.1=.inr (.inl s))∨p.1=.inr (.inr s))
    (hSend:∀p∈labelsA,∀j q,p.2=.inr (.inl ⟨j,q⟩)→∃v∈labelsA,v.1=j)
    (hInput:(labelsA.map Sigma.fst).Nodup)
    (hm:actualOldProvenancePhysicalMatch432 Wa
      (actualExplicitAbsoluteIncomingSetJan02 Oa Ca labelsA)
      (actualExplicitAbsoluteComparisonSetJan02 Oa Ca labelsA)
      (actualIntrinsicAbsoluteAssignmentJan02 Wa labelsA hRaw hSend)):
    ∃hRawR:∀p∈labelsR,∃s,(p.1=.inr (.inl s))∨p.1=.inr (.inr s),
      ∃hSendR:∀p∈labelsR,∀j q,p.2=.inr (.inl ⟨j,q⟩)→∃v∈labelsR,v.1=j,
      (labelsR.map Sigma.fst).Nodup∧
      actualOldProvenancePhysicalMatch432 Wr
        (actualExplicitAbsoluteIncomingSetJan02 Or Cr labelsR)
        (actualExplicitAbsoluteComparisonSetJan02 Or Cr labelsR)
        (actualIntrinsicAbsoluteAssignmentJan02 Wr labelsR hRawR hSendR):=by
  let hR:=actualIntrinsicReferenceAssignmentRawJan02 Wr Wa openIso pairIso labelsR hRaw
  let hS:=actualIntrinsicReferenceAssignmentSendJan02 Wr Wa openIso pairIso labelsR hSend
  refine ⟨hR,hS,actualIntrinsicReferenceAssignmentUniqueJan02 Wr Wa openIso pairIso labelsR hInput,?_⟩
  exact actualIntrinsicReferenceMatchFromLabelsJan02 Wr Wa openIso pairIso labelsR
    _ _ _ _ (actualIntrinsicReferenceIncomingSetEqJan02 Wr Wa openIso pairIso labelsR).symm
    (actualIntrinsicReferenceComparisonSetEqJan02 Wr Wa openIso pairIso labelsR).symm
    (actualIntrinsicAbsoluteAssignmentJan02 Wr labelsR hR hS)
    (actualIntrinsicAbsoluteAssignmentJan02 Wa labelsA hRaw hSend)
    (actualIntrinsicAbsoluteOriginalLabelAtMemJan02 Wr labelsR hR hS)
    (actualIntrinsicAbsoluteOriginalLabelAtMemJan02 Wa labelsA hRaw hSend) hInput hm

end
end Step17Source.Occupied.Marked
