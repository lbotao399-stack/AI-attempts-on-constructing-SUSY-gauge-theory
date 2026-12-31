import OriginalActualWickOrderedRecords851
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Every actual ordered Wick record contains each original
occurrence exactly once as an open or one of the two paired
endpoints; all sends target a later occurrence in the fixed
three-list order. This is not a word/site equality assumption. -/
namespace XuGap.ActualWickRecordCoverage851
open ActualWickOrderedRecords851
variable {S:Type*}

def pairEndpoints (ps:List (S×S)):List S:=ps.flatMap (fun p=>[p.1,p.2])
def recordSlots (t:WickRecord S):List S:=t.opens++pairEndpoints t.pairs

theorem pairEndpoints_append (p q:List (S×S)):pairEndpoints (p++q)=pairEndpoints p++pairEndpoints q:=by
  simp [pairEndpoints,List.flatMap_append]

theorem actualFirstContractSlotPerm (i:S)(w:List S):
    ∀ t∈firstContractRecords i w,(recordSlots t).Perm (i::w):=by
  induction w with
  | nil=>simp [firstContractRecords]
  | cons j js ih=>
    intro t ht
    simp only [firstContractRecords,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨q,hq,rfl⟩
    · change (js++[i,j]).Perm (i::j::js)
      exact List.perm_append_comm
    · change (j::recordSlots q).Perm (i::j::js)
      exact ((ih q hq).cons j).trans (List.Perm.swap i j js)

theorem actualExtendSlotPerm (i:S)(t:WickRecord S):
    ∀ q∈extendFirstRecord i t,(recordSlots q).Perm (i::recordSlots t):=by
  intro q hq
  simp only [extendFirstRecord,List.mem_cons,List.mem_map] at hq
  rcases hq with rfl|⟨p,hp,rfl⟩
  · exact List.Perm.refl _
  · unfold recordSlots
    rw [pairEndpoints_append,←List.append_assoc]
    exact (actualFirstContractSlotPerm i t.opens p hp).append_right (pairEndpoints t.pairs)

theorem actualWickRecordSlots (w:List S):∀ t∈actualWickRecords w,(recordSlots t).Perm w:=by
  induction w with
  | nil=>
    intro t ht
    simp [actualWickRecords] at ht
    subst t
    exact List.Perm.refl _
  | cons i w ih=>
    intro t ht
    obtain ⟨q,hq,ht⟩:=List.mem_flatMap.mp ht
    exact (actualExtendSlotPerm i q t ht).trans ((ih q hq).cons i)

theorem actualRecordNodup (w:List S)(hw:w.Nodup)(t:WickRecord S)(ht:t∈actualWickRecords w):
    (recordSlots t).Nodup:=(actualWickRecordSlots w t ht).nodup_iff.mpr hw

theorem actualOpenInInput (w:List S)(t:WickRecord S)(ht:t∈actualWickRecords w):
    ∀ i∈t.opens,i∈w:=by
  intro i hi
  exact (actualWickRecordSlots w t ht).mem_iff.mp (List.mem_append_left _ hi)

theorem actualFirstContractPair (i:S)(w:List S):
    ∀ t∈firstContractRecords i w,∃ j∈w,t.pairs=[(i,j)]:=by
  induction w with
  | nil=>simp [firstContractRecords]
  | cons j js ih=>
    intro t ht
    simp only [firstContractRecords,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨q,hq,rfl⟩
    · exact ⟨j,List.mem_cons_self,rfl⟩
    · obtain ⟨p,hp,he⟩:=ih q hq
      exact ⟨p,List.mem_cons_of_mem _ hp,he⟩

theorem actualWickForwardPairs {K:Type*}[LT K](key:S→K)(w:List S)
    (hw:w.Pairwise (fun i j=>key i<key j)):
    ∀ t∈actualWickRecords w,∀ p∈t.pairs,key p.1<key p.2:=by
  induction w with
  | nil=>
    intro t ht
    simp [actualWickRecords] at ht
    subst t
    simp
  | cons i w ih=>
    intro t ht p hp
    have hw':=(List.pairwise_cons.mp hw)
    obtain ⟨q,hq,ht⟩:=List.mem_flatMap.mp ht
    simp only [extendFirstRecord,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨z,hz,rfl⟩
    · exact ih hw'.2 q hq p hp
    · change p∈z.pairs++q.pairs at hp
      rw [List.mem_append] at hp
      rcases hp with hp|hp
      · obtain ⟨j,hj,he⟩:=actualFirstContractPair i q.opens z hz
        rw [he] at hp
        rw [List.mem_singleton] at hp
        subst p
        exact hw'.1 j (actualOpenInInput w q hq j hj)
      · exact ih hw'.2 q hq p hp

end XuGap.ActualWickRecordCoverage851
#print axioms XuGap.ActualWickRecordCoverage851.pairEndpoints_append
#print axioms XuGap.ActualWickRecordCoverage851.actualFirstContractSlotPerm
#print axioms XuGap.ActualWickRecordCoverage851.actualExtendSlotPerm
#print axioms XuGap.ActualWickRecordCoverage851.actualWickRecordSlots
#print axioms XuGap.ActualWickRecordCoverage851.actualRecordNodup
#print axioms XuGap.ActualWickRecordCoverage851.actualOpenInInput
#print axioms XuGap.ActualWickRecordCoverage851.actualFirstContractPair
#print axioms XuGap.ActualWickRecordCoverage851.actualWickForwardPairs
