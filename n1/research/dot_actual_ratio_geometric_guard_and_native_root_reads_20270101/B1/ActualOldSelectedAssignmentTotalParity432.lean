import ActualOldActualWickTotalParity432
import OriginalActualWickGeneratedBase851

/-! Exact parity of ONE actual selected coordinate path
assignment, not just the fully summed Wick polynomial.
Unmatched decorations vanish by original donor. A matched
record has exactly its true open slots; pair endpoints are
removed twice, so arbitrary pregraph provenance selection
cannot break the word parity. Source-only. -/
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickRecordDecoration851 ActualRecordPathAssignments851
  ActualSignedWickAssignmentRead851 ActualExteriorCoefficientRead851
  ActualOrderedPathProduct851
open scoped BigOperators
noncomputable section
variable {n:ℕ}{Out:Type}[LinearOrder Out][Fintype Out]
variable {O:Fin n→Type}
variable {P:(i:Fin n)→Fin n→Type}

theorem actualOldMatchedOpenMembership432
    (t:WickRecord (Fin n))(ht:t∈actualOrderedRecordRoster n)
    (d:∀i,SlotChoice (O:=O)(P:=P) i)(hm:generatedMatch t d)
    (target:∀i,O i→Out)(i:Fin n):
    (actualAssignedTarget target i (d i)).isSome=true↔i∈t.opens:=by
  classical
  have ht':t∈actualWickRecords (List.finRange n):=by simpa [actualOrderedRecordRoster] using ht
  have hp:=actualWickRecordSlots (List.finRange n) t ht'
  have hn: (recordSlots t).Nodup:=hp.nodup_iff.mpr (List.nodup_finRange n)
  have hopen:i∈t.opens↔i∉pairEndpoints t.pairs:=by
    constructor
    · intro ho hpair
      exact (List.nodup_append.mp hn).2.2 i ho i hpair rfl
    · intro h
      have hi:i∈recordSlots t:=hp.mem_iff.mpr (by simp)
      simpa [recordSlots,h] using hi
  have he:actualRecordDecoration (Function.Embedding.refl _) t.pairs i=.openSlot↔
      i∉pairEndpoints t.pairs:=by
    rw [actualPairEndpointMem]
    unfold actualRecordDecoration
    split <;> rename_i hh
    · simp [hh]
    · split <;> rename_i hh'
      all_goals simp [hh,hh']
  rw [hopen,←he,hm i]
  cases hd:d i with
  | inl p=>simp [actualAssignedTarget,generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851,hd]
  | inr q=>
    cases q <;> simp [actualAssignedTarget,generatedSlotDecoration,actualPathChoiceKey,
      actualChoiceDecoration851,hd]

theorem actualOldFilterMapLength432{A B:Type}(w:List A)(f:A→Option B):
    (w.filterMap f).length=(w.filter (fun i=>(f i).isSome)).length:=by
  induction w with
  | nil=>rfl
  | cons i w ih=>
    cases h:f i <;> simp [h,ih]

theorem actualOldMatchedOpenLength432
    (t:WickRecord (Fin n))(ht:t∈actualOrderedRecordRoster n)
    (d:∀i,SlotChoice (O:=O)(P:=P) i)(hm:generatedMatch t d)
    (target:∀i,O i→Out):
    ((List.finRange n).filterMap (fun i=>actualAssignedTarget target i (d i))).length=
      t.opens.length:=by
  classical
  rw [actualOldFilterMapLength432]
  let L:=(List.finRange n).filter (fun i=>(actualAssignedTarget target i (d i)).isSome)
  have hL:L.Nodup:=(List.nodup_finRange n).filter _
  have ht':t∈actualWickRecords (List.finRange n):=by simpa [actualOrderedRecordRoster] using ht
  have hN:=actualRecordNodup _ (List.nodup_finRange n) t ht'
  have hO:t.opens.Nodup:=(List.nodup_append.mp hN).1
  have hSet:L.toFinset=t.opens.toFinset:=by
    ext i
    simp [L,List.mem_filter,actualOldMatchedOpenMembership432 t ht d hm target i]
  change L.length=t.opens.length
  rw [←List.toFinset_card_of_nodup hL,hSet,List.toFinset_card_of_nodup hO]

theorem actualOldSelectedRecordPathParity432
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)
    (out:Finset Out)(t:WickRecord (Fin n))(ht:t∈actualOrderedRecordRoster n)
    (d:∀i,SlotChoice (O:=O)(P:=P) i)
    (hn:actualRecordPathRead a c target h out t d≠0):
    out.card%2=n%2:=by
  classical
  have hm:generatedMatch t d:=by
    by_contra hbad
    exact hn (actualRecordPathMismatchZero a c target h out t d hbad)
  unfold actualRecordPathRead markedSlotValue at hn
  unfold generatedMatch at hm
  simp only [hm,if_true] at hn
  rw [actualOrderedProductFinRange,actualAssignedKernelProduct,smul_smul] at hn
  let w:List Out:=(List.finRange n).filterMap (fun i=>actualAssignedTarget target i (d i))
  have hw:actualOutputCoefficient out (openProduct (signedBasis Out) w)≠0:=by
    intro hz
    exact hn (by simp [w,hz,map_smul])
  have hp:=actualOldActualOpenWordParity432 (signedBasis Out) w out hw
  have hlen:w.length=t.opens.length:=actualOldMatchedOpenLength432 t ht d hm target
  have ht':t∈actualWickRecords (List.finRange n):=by simpa [actualOrderedRecordRoster] using ht
  have he:t.opens.length+2*t.pairs.length=n:=by
    simpa [recordSlots,actualOldActualPairEndpointLength432] using
      (actualWickRecordSlots (List.finRange n) t ht').length_eq
  omega

theorem actualOldGeneratedPayloadParity432
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)
    (out:Finset Out)(d:∀i,SlotChoice (O:=O)(P:=P) i)
    (hn:generatedActualPayload a c target h out d≠0):
    out.card%2=n%2:=by
  by_contra hp
  apply hn
  unfold generatedActualPayload
  exact Finset.sum_eq_zero (fun t ht=>by
    by_contra he;exact hp (actualOldSelectedRecordPathParity432 a c target h out t ht d he))

end
end XuGap.ActualWickGeneratedBase851
