import ActualIntrinsicAbsoluteAssignmentDecodeJan02
import ActualOldComparisonOwnedSurvivorFirst432
import ActualOldProvenanceSlotOwner432

/-! Exact native, source-only, ownership replay needed by the
realized static leaf inverse. Original selected absolute
input label cannot be reassigned by the local canonical
decoder. Original comparison owner is FIRST genuine raw
same-signed occurrence, not the first surviving numerical
coefficient. The order-preserving local raw word restriction
and full same-sign fibre are the actual comparison incidence
receipts, not arbitrary covariance deletion. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section

section Absolute
variable {N M:ℕ+}{Read:Type}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
 [LinearOrder (Slot M.val)][LinearOrder (SignedSlot (Slot M.val))]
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

/-- The exact immutable decoded input key has only one
actual absolute physical label. Its selected physical path
atom therefore equals the original realized label at this
input, including the true dependent send target. -/
theorem actualIntrinsicAbsoluteAssignmentOriginReplayJan02
    (hN:actualIntrinsicAbsoluteInputLegalJan02 W labels)
    (i:Fin _)(p:Label)(hp:p∈labels)(hk:p.1=LKey i):
    actualExplicitAbsoluteSlotLabelJan02 LKey OP CP
      (actualIntrinsicAbsoluteAssignmentJan02 W labels hRaw hSend) i=p:=by
  classical
  change (labels.map Sigma.fst).Nodup at hN
  rw [actualIntrinsicAbsoluteAssignment_labelJan02]
  let q:=actualIntrinsicAbsoluteLabelAtJan02 W labels hRaw i
  have hq:q∈labels:=(actualIntrinsicAbsoluteLabelAt_specJan02 W labels hRaw i).1
  have hqk:q.1=LKey i:=(actualIntrinsicAbsoluteLabelAt_specJan02 W labels hRaw i).2
  obtain ⟨a,ha,hqa⟩:=List.mem_iff_getElem.mp hq
  obtain ⟨b,hb,hpb⟩:=List.mem_iff_getElem.mp hp
  have ha':a<(labels.map Sigma.fst).length:=by simpa
  have hb':b<(labels.map Sigma.fst).length:=by simpa
  have hkeys:(labels.map Sigma.fst)[a]'ha'=(labels.map Sigma.fst)[b]'hb':=by
    simp only [List.getElem_map,hqa,hpb]
    exact hqk.trans hk.symm
  have hab:a=b:=(hN.getElem_inj_iff (hi:=ha') (hj:=hb')).mp hkeys
  subst b
  exact hqa.symm.trans hpb
end Absolute

section Inherited
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
variable (Ag Al:Basis)(bg bl:List (Basis×Basis))
variable (hg:actualOldValidBasisProvenance432 Ag bg)
variable (hl:actualOldValidBasisProvenance432 Al bl)
variable (ι:Fin bl.length↪o Fin bg.length)
variable (hBasis:∀i,(bg.get (ι i)).1=(bl.get i).1)
variable (a:↥Al)(ha:a.val∈Ag)

/-- With the actual original first basis groups retained in
their relative order, the original physical inherited
owner is recovered even when the cumulative suffix sets
outside this component have changed. Only the true first
subset is used, as in original ratio unit insertion. -/
theorem actualIntrinsicInheritedOwnerReplayJan02:
    actualOldProvenanceOwner432 Ag bg hg ⟨a.val,ha⟩=
      ι (actualOldProvenanceOwner432 Al bl hl a):=by
  let i:=actualOldProvenanceOwner432 Al bl hl a
  have hi:a.val∈(bl.get i).1:=actualOldProvenanceOwner_mem432 Al bl hl a
  have hgmem:a.val∈(bg.get (ι i)).1:=by rw [hBasis];exact hi
  obtain ⟨j,hj,hu⟩:=actualOldValidBasisProvenance_uniqueOwner432 Ag bg hg a.val ha
  exact (hu _ (actualOldProvenanceOwner_mem432 Ag bg hg ⟨a.val,ha⟩)).trans
    (hu _ hgmem).symm
end Inherited

section Comparison
variable {F Read ChartG ChartL RegionG RegionL:Type}
 [DecidableEq F][DecidableEq RegionG][DecidableEq RegionL]
variable (wG:ActualOldOwnedPricedWord432 F Read ChartG RegionG)
variable (wL:ActualOldOwnedPricedWord432 F Read ChartL RegionL)
variable (owner:RegionL→RegionG)
variable (ι:Fin wL.letters.length↪o Fin wG.letters.length)
variable (hLetter:∀i,(wG.letters.get (ι i))=
      (owner (wL.letters.get i).1,(wL.letters.get i).2))
variable (a:SignedSlot F)(hG:a∈wG.value.raw)(hL:a∈wL.value.raw)
variable (hAll:∀j:Fin wG.letters.length,(wG.letters.get j).2=a→j∈Set.range ι)

/-- On a genuinely restricted wL word, every raw same-sign
occurrence remains in the selected component. Therefore the
first original sign occurrence, not merely some surviving
letter, is exactly the transported wL first occurrence. -/
theorem actualIntrinsicComparisonFirstReplayJan02:
    ι (actualOldComparisonSurvivorFirst432 wL a hL)=
      actualOldComparisonSurvivorFirst432 wG a hG:=by
  let i:=actualOldComparisonSurvivorFirst432 wL a hL
  let j:=actualOldComparisonSurvivorFirst432 wG a hG
  have hi:(wG.letters.get (ι i)).2=a:=by
    rw [hLetter i]
    exact actualOldComparisonSurvivorFirst_mem432 wL a hL
  have hj:(wG.letters.get j).2=a:=actualOldComparisonSurvivorFirst_mem432 wG a hG
  have hle:j≤ι i:=actualOldComparisonSurvivorFirst_le432 wG a hG (ι i) hi
  obtain ⟨k,hk⟩:=hAll j hj
  have hl:(wL.letters.get k).2=a:=by
    have hh:=congrArg Prod.snd (hLetter k)
    rw [hk,hj] at hh
    exact hh.symm
  have hmin:i≤k:=actualOldComparisonSurvivorFirst_le432 wL a hL k hl
  have hge:ι i≤j:=hk ▸ ι.monotone hmin
  exact le_antisymm hge hle

theorem actualIntrinsicComparisonOwnerReplayJan02:
    owner (actualOldComparisonSurvivorRegion432 wL a hL)=
      actualOldComparisonSurvivorRegion432 wG a hG:=by
  unfold actualOldComparisonSurvivorRegion432
  have h:=congrArg Prod.fst (hLetter (actualOldComparisonSurvivorFirst432 wL a hL))
  rw [actualIntrinsicComparisonFirstReplayJan02 wG wL owner ι hLetter a hG hL hAll] at h
  exact h.symm
end Comparison

section Ordered
variable {Label Key:Type}[DecidableEq Key]
variable (belongs:Label→Bool)(globalOwner localOwner:Label→Key)

/-- Actual per-key ordered absolute assignment list, not
the union of all labels. Once the same physical inputs and
the true original first owners are reconstructed, restriction
of the actual sorted two-list label source is exact. -/
theorem actualIntrinsicOwnedAbsoluteFilterReplayJan02
    (g:List Label)(k:Key)
    (hOwner:∀a∈g,belongs a=true→localOwner a=globalOwner a)
    (hInside:∀a∈g,globalOwner a=k→belongs a=true):
    (g.filter belongs).filter (fun a=>localOwner a=k)=
      g.filter (fun a=>globalOwner a=k):=by
  induction g with
  | nil=>rfl
  | cons a g ih=>
    have hT:=ih (fun x hx=>hOwner x (by simp [hx])) (fun x hx=>hInside x (by simp [hx]))
    cases hb:belongs a with
    | false=>
      have hn:globalOwner a≠k:=by
        intro he
        have hh:=hInside a (by simp) he
        rw [hb] at hh
        contradiction
      simpa [List.filter_cons,hb,hn] using hT
    | true=>
      have he:=hOwner a (by simp) hb
      simp [List.filter_cons,hb,he,hT]
end Ordered

end
end Step17Source.Occupied.Marked
