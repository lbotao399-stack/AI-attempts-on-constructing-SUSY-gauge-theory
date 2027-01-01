import Step05ActualSelectedWickRecordComponentParity432
import OriginalActualSignedWickAssignmentRead851

/-! True actual assignment opens precisely the original surviving
Wick-record occurrences. No loss of local parity except a zero
canonical collision. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualWickOrderedRecords851 XuGap.ActualWickRecordCoverage851
  XuGap.ActualWickRecordDecoration851 XuGap.ActualRecordPathAssignments851
  XuGap.ActualWickGeneratedBase851 XuGap.ActualSignedWickAssignmentRead851
  XuGap.MagneticGrid
variable {n:ℕ}{Out:Type}[LinearOrder Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]

theorem actualWickRecordOpenIff432 (t:WickRecord (Fin n))
    (ht:t∈actualWickRecords (List.finRange n))(i:Fin n):
    actualRecordDecoration (Function.Embedding.refl (Fin n)) t.pairs i=.openSlot↔i∈t.opens:=by
  classical
  have hn:=actualRecordNodup _ (List.nodup_finRange n) t ht
  have hnodes:=actualWickRecordSlots _ t ht
  constructor
  · intro h
    have hi:i∈recordSlots t:=hnodes.mem_iff.mpr (by simp)
    rcases List.mem_append.mp hi with h'|h'
    · exact h'
    · obtain ⟨p,hp,hpi⟩:=List.mem_flatMap.mp h'
      have hcase:i=p.1∨i=p.2:=by simpa using hpi
      have hpn:(pairEndpoints t.pairs).Nodup:=(List.nodup_append.mp hn).2.1
      rcases hcase with rfl|rfl
      · rw [actualRecordSend _ _ hpn _ _ hp] at h
        contradiction
      · rw [actualRecordAccept _ _ hpn _ _ hp] at h
        contradiction
  · intro hi
    have hd:=List.nodup_append.mp hn |>.2.2
    have hn1:¬∃j,(i,j)∈t.pairs:=by
      rintro ⟨j,hj⟩
      exact hd hi (List.mem_flatMap.mpr ⟨(i,j),hj,by simp⟩)
    have hn2:¬∃j,(j,i)∈t.pairs:=by
      rintro ⟨j,hj⟩
      exact hd hi (List.mem_flatMap.mpr ⟨(j,i),hj,by simp⟩)
    unfold actualRecordDecoration
    rw [dif_neg hn1,if_neg hn2]

theorem actualAssignedTargetOpenIff432 (target:∀i,O i→Out)
    (t:WickRecord (Fin n))(d:∀i,SlotChoice (O:=O) (P:=P) i)
    (ht:t∈actualWickRecords (List.finRange n))(hm:generatedMatch t d)(i:Fin n):
    (actualAssignedTarget target i (d i)).isSome=true↔i∈t.opens:=by
  rw [←actualWickRecordOpenIff432 t ht i,hm i]
  cases d i with
  | inl p=>simp [actualAssignedTarget,generatedSlotDecoration,actualPathChoiceKey,
      actualChoiceDecoration851]
  | inr p=>cases p <;> simp [actualAssignedTarget,generatedSlotDecoration,
      actualPathChoiceKey,actualChoiceDecoration851]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualAssignedTargetOpenIff432
