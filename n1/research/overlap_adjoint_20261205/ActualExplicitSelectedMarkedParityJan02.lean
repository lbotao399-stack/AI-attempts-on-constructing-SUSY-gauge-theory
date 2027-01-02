import ActualChartGeneratedPerBasisEnvelope432
import ActualExplicitSelectedPostEvenProductJan02

/-! Actual selected contraction parity, before numerical integration.
A send/accept pair removes exactly two original numbered slots.
This uses generatedMatch on the exact original record; it is not
inferred from the norm of a summed coefficient. -/
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickRecordDecoration851 ActualWickUniqueness851
  ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
  ActualExteriorCoefficientRead851 ActualCanonicalOpenWord851
noncomputable section
variable {n:ℕ}{Out:Type}[LinearOrder Out][Fintype Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]

theorem actualPairEndpointLengthJan02 {S:Type*}(ps:List (S×S)):
    (pairEndpoints ps).length=2*ps.length:=by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>simp [pairEndpoints,ih]; omega

theorem actualSelectedRecordLengthJan02(t:WickRecord (Fin n))
    (ht:t∈actualOrderedRecordRoster n):
    t.opens.length+2*t.pairs.length=n:=by
  have hp:=actualWickRecordSlots (List.finRange n) t
    (by simpa [actualOrderedRecordRoster] using ht)
  simpa [recordSlots,actualPairEndpointLengthJan02] using hp.length_eq

/-- Original decoration says open ONLY at the original surviving
slot. The record coverage excludes a hidden omitted input. -/
theorem actualSelectedOpenSlotIffJan02(t:WickRecord (Fin n))
    (ht:t∈actualOrderedRecordRoster n)
    (d:∀i,SlotChoice (O:=O)(P:=P) i)(hm:generatedMatch t d)(i:Fin n):
    (∃p,d i=.inl p)↔i∈t.opens:=by
  classical
  have hm0:=hm i
  have ht':t∈actualWickRecords (List.finRange n):=by
    simpa [actualOrderedRecordRoster] using ht
  have hn:=actualRecordNodup _ (List.nodup_finRange n) t ht'
  have hcover:i∈recordSlots t:=(actualWickRecordSlots _ t ht').mem_iff.mpr (by simp)
  constructor
  · rintro ⟨p,hp⟩
    by_contra h
    have hend:i∈pairEndpoints t.pairs:=by
      simpa [recordSlots,h] using hcover
    obtain ⟨q,hq,hi⟩:=List.mem_flatMap.mp hend
    rcases q with ⟨a,b⟩
    have hpN:(pairEndpoints t.pairs).Nodup:=(List.nodup_append.mp hn).2.1
    simp at hi
    rcases hi with rfl|rfl
    · rw [actualRecordSend _ _ hpN a b hq,hp] at hm0
      simp [generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851] at hm0
    · rw [actualRecordAccept _ _ hpN a b hq,hp] at hm0
      simp [generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851] at hm0
  · intro hi
    have hno:=actualOpenNotEndpoint t hn i hi
    have hsend:¬∃j,(i,j)∈t.pairs:=by
      rintro ⟨j,hj⟩
      exact hno (actualPairEndpointMem _ _ hj).1
    have haccept:¬∃j,(j,i)∈t.pairs:=by
      rintro ⟨j,hj⟩
      exact hno (actualPairEndpointMem _ _ hj).2
    have hopen:generatedSlotDecoration i (d i)=.openSlot:=by
      rw [←hm0]
      simp [actualRecordDecoration,hsend,haccept]
    cases hd:d i with
    | inl p=>exact ⟨p,hd⟩
    | inr q=>
      rcases q with q|q <;>
        simp [hd,generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851] at hopen

/-- Each actual surviving OPEN occurrence pays one output degree,
even when two target labels coincide (where the final exterior
coefficient is zero). Both send and accept map to no output. -/
theorem actualSelectedOpenWordLengthJan02
    (target:∀i,O i→Out)(d:∀i,SlotChoice (O:=O)(P:=P) i)
    (t:WickRecord (Fin n))(ht:t∈actualOrderedRecordRoster n)
    (hm:generatedMatch t d):
    (actualAssignedOpenWord432 target d).length=t.opens.length:=by
  classical
  let Q:=fun i:Fin n=>i∈t.opens
  have hcount:∀w:List (Fin n),(w.filterMap (fun i=>actualAssignedTarget target i (d i))).length=
      (w.filter Q).length:=by
    intro w
    induction w with
    | nil=>rfl
    | cons i w ih=>
      have h:=actualSelectedOpenSlotIffJan02 t ht d hm i
      cases hd:d i with
      | inl p=>
        have hi:i∈t.opens:=h.mp ⟨p,hd⟩
        simp [Q,hd,hi,actualAssignedTarget,ih]
      | inr q=>
        have hi:i∉t.opens:=by
          intro hi
          obtain ⟨p,hp⟩:=h.mpr hi
          rw [hd] at hp
          contradiction
        simp [Q,hd,hi,actualAssignedTarget,ih]
  have ht':t∈actualWickRecords (List.finRange n):=by
    simpa [actualOrderedRecordRoster] using ht
  have hn:t.opens.Nodup:=(List.nodup_append.mp
    (actualRecordNodup _ (List.nodup_finRange n) t ht')).1
  have hf:((List.finRange n).filter Q).Nodup:=List.Nodup.filter _ (List.nodup_finRange n)
  have he:((List.finRange n).filter Q).toFinset=t.opens.toFinset:=by
    ext i
    simp [Q]
  unfold actualAssignedOpenWord432
  rw [hcount,←List.toFinset_card_of_nodup hf,he,List.toFinset_card_of_nodup hn]

theorem actualSelectedOpenParityJan02
    (target:∀i,O i→Out)(d:∀i,SlotChoice (O:=O)(P:=P) i)
    (t:WickRecord (Fin n))(ht:t∈actualOrderedRecordRoster n)
    (hm:generatedMatch t d):
    (actualAssignedOpenWord432 target d).length%2=n%2:=by
  rw [actualSelectedOpenWordLengthJan02 target d t ht hm]
  have h:=actualSelectedRecordLengthJan02 t ht
  omega
end
end XuGap.ActualWickGeneratedBase851
