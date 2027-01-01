import ActualOldSelectedAssignmentSignedCharge432
import ActualOldThreeListPhysicalChiralPathCoeff432

/-! A live numbered assignment forces every actual chosen scalar
path coefficient nonzero. Thus zero-valued structural wrong-charge
labels need not be deleted from the original graph/eligibility. -/
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickRecordDecoration851 ActualRecordPathAssignments851
  ActualSignedWickAssignmentRead851 ActualExteriorCoefficientRead851
  ActualOrderedPathProduct851 ActualGeneratedPathRow851 XuGap.MagneticGrid
open scoped BigOperators
noncomputable section
variable {n:ℕ}{Out:Type}[LinearOrder Out][Fintype Out]
variable {O:Fin n→Type}{P:(i:Fin n)→Fin n→Type}

theorem actualOldSelectedLiveSlotCoeff432
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)
    (out:Finset Out)(t:WickRecord (Fin n))
    (d:∀i,SlotChoice (O:=O)(P:=P) i)
    (hn:actualRecordPathRead a c target h out t d≠0)(i:Fin n):
    actualAssignedCoeff a c h i (d i)≠0:=by
  classical
  have hm:generatedMatch t d:=by
    by_contra hbad
    exact hn (actualRecordPathMismatchZero a c target h out t d hbad)
  unfold actualRecordPathRead markedSlotValue at hn
  unfold generatedMatch at hm
  simp only [hm,if_true] at hn
  rw [actualOrderedProductFinRange,actualAssignedKernelProduct,smul_smul] at hn
  intro hz
  have hp:((List.finRange n).map (fun i=>actualAssignedCoeff a c h i (d i))).prod=0:=by
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨i,by simp,hz⟩
  exact hn (by simp [hp])

theorem actualOldSelectedRecordLiveSignedCharge432(ch:Out→ZMod 4)(input:Fin n→ZMod 4)
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)
    (out:Finset Out)(t:WickRecord (Fin n))(ht:t∈actualOrderedRecordRoster n)
    (d:∀i,SlotChoice (O:=O)(P:=P) i)
    (hOpen:∀i p,a i p≠0→ch (target i p)=input i)
    (hPair:∀i j p,c i j p≠0→input i+input j=0)
    (hn:actualRecordPathRead a c target h out t d≠0):
    ∑o∈out,ch o=((List.finRange n).map input).sum:=by
  classical
  have hl:=actualOldSelectedLiveSlotCoeff432 a c target h out t d hn
  have hm:generatedMatch t d:=by
    by_contra hbad
    exact hn (actualRecordPathMismatchZero a c target h out t d hbad)
  apply actualOldSelectedRecordPathSignedCharge432 ch input a c target h out t ht d ?_ ?_ hn
  · intro i o ho
    cases hd:d i with
    | inl p=>
      have he:target i p=o:=by simpa [actualAssignedTarget,hd] using ho
      have hp:a i p≠0:=by simpa [actualAssignedCoeff,actualPathChoiceCoeff,hd] using hl i
      exact he ▸ hOpen i p hp
    | inr q=>cases q <;> simp [actualAssignedTarget,hd] at ho
  · intro p hp
    have ht':t∈actualWickRecords (List.finRange n):=by simpa [actualOrderedRecordRoster] using ht
    have hn':(pairEndpoints t.pairs).Nodup:=
      (List.nodup_append.mp (actualRecordNodup _ (List.nodup_finRange n) t ht')).2.1
    have hSend:=actualRecordSend (Function.Embedding.refl (Fin n)) t.pairs hn' p.1 p.2 hp
    have hd0:= (hm p.1).symm.trans hSend
    cases hd:d p.1 with
    | inl q=>simp [generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851,hd] at hd0
    | inr q=>
      cases q with
      | inr q=>simp [generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851,hd] at hd0
      | inl q=>
        rcases q with ⟨j,v⟩
        have he:j=p.2:=by simpa [generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851,hd] using hd0
        have hv:c p.1 j v≠0:=by
          intro hz
          exact hl p.1 (by simp [actualAssignedCoeff,actualPathChoiceCoeff,hd,hz])
        exact he ▸ hPair p.1 j v hv

theorem actualOldGeneratedPayloadLiveSignedCharge432(ch:Out→ZMod 4)(input:Fin n→ZMod 4)
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)
    (out:Finset Out)(d:∀i,SlotChoice (O:=O)(P:=P) i)
    (hOpen:∀i p,a i p≠0→ch (target i p)=input i)
    (hPair:∀i j p,c i j p≠0→input i+input j=0)
    (hn:generatedActualPayload a c target h out d≠0):
    ∑o∈out,ch o=((List.finRange n).map input).sum:=by
  by_contra hbad
  apply hn
  unfold generatedActualPayload
  exact Finset.sum_eq_zero (fun t ht=>by
    by_contra he
    exact hbad (actualOldSelectedRecordLiveSignedCharge432 ch input a c target h out t ht d hOpen hPair he))

end
end XuGap.ActualWickGeneratedBase851
