import OriginalActualWickGeneratedBase851

/-! Exact original generated record implies every actual selected
sender precedes its actual acceptor in the canonical Fin word.
This is the mixed-side order receipt needed by the genuine
whole-site uncolored potential decoder; no numeric coefficient test. -/
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickRecordDecoration851 ActualRecordPathAssignments851
  ActualGeneratedPathRow851
noncomputable section
variable {n:ℕ}
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]

theorem actualOriginalGeneratedSendForwardJan02(t:WickRecord (Fin n))
    (ht:t∈actualOrderedRecordRoster n)
    (d:∀i,SlotChoice (O:=O)(P:=P) i)(hm:generatedMatch t d)
    (i j:Fin n)(p:P i j)(he:d i=.inr (.inl ⟨j,p⟩)) : i<j:=by
  classical
  have hs:actualRecordDecoration (Function.Embedding.refl (Fin n)) t.pairs i=.send j:=by
    rw [hm i,he]
    rfl
  obtain ⟨k,hk,heq⟩:=actualRecordSendIff (Function.Embedding.refl (Fin n)) t.pairs i j hs
  have hk0:k=j:=heq
  subst k
  have ht0:t∈actualWickRecords (List.finRange n):=by
    simpa [actualOrderedRecordRoster] using ht
  exact actualWickForwardPairs id (List.finRange n) (actualFinRangeSorted n) t ht0 (i,j) hk

end
end XuGap.ActualWickGeneratedBase851
#print axioms XuGap.ActualWickGeneratedBase851.actualOriginalGeneratedSendForwardJan02
