import OriginalActualWickUniqueness851
import OriginalActualOrderedPathProduct851
import Mathlib.Tactic

/-! The actual three-list decoration reconstructs its ordered open
and ordered sender lists on the very same physical occurrence roster.
No arbitrary ordering of output kernels or multiplication of
noncommuting exterior factors is introduced. -/
namespace XuGap.ActualWickDecorationLists851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
 ActualWickRecordDecoration851 ActualWickUniqueness851
 XuGap.MagneticGrid CliffordAlgebra
noncomputable section
variable {S V:Type}[LinearOrder S][AddCommGroup V][Module ℂ V]

def actualDecorationOpen (D:S→ActualJoinedDecoration432 S)(i:S):Bool:=
  match D i with
  | .openSlot=>true
  | _=>false

def actualDecorationPair (D:S→ActualJoinedDecoration432 S)(i:S):Option (S×S):=
  match D i with
  | .send j=>some (i,j)
  | _=>none

omit [LinearOrder S] in
theorem actualDecorationPairRead (D:S→ActualJoinedDecoration432 S)(i:S)(p:S×S):
    actualDecorationPair D i=some p ↔ p.1=i ∧ D i=.send p.2:=by
  cases h:D i with
  | openSlot=>simp [actualDecorationPair,h]
  | accept=>simp [actualDecorationPair,h]
  | send j=>cases p; simp [actualDecorationPair,h,eq_comm]

omit [LinearOrder S] in
theorem actualDecorationOpenRead (D:S→ActualJoinedDecoration432 S)(i:S):
    actualDecorationOpen D i=true↔D i=.openSlot:=by
  cases h:D i <;> simp [actualDecorationOpen,h]

omit [LinearOrder S] in
theorem actualRecordOpenFromDecoration (w:List S)(hw:w.Nodup)(t:WickRecord S)
    (ht:t∈actualWickRecords w)(i:S)(hi:i∈w):
    i∈t.opens↔actualRecordDecoration (Function.Embedding.refl S) t.pairs i=.openSlot:=by
  classical
  have hn:(recordSlots t).Nodup:=actualRecordNodup w hw t ht
  constructor
  · intro ho
    have hd:=actualOpenNotEndpoint t hn i ho
    have h1:¬∃j,(i,j)∈t.pairs:=by
      rintro ⟨j,hj⟩
      exact hd (actualPairEndpointMem (i,j) t.pairs hj).1
    have h2:¬∃j,(j,i)∈t.pairs:=by
      rintro ⟨j,hj⟩
      exact hd (actualPairEndpointMem (j,i) t.pairs hj).2
    simp [actualRecordDecoration,h1,h2]
  · intro he
    have hn':(pairEndpoints t.pairs).Nodup:=(List.nodup_append.mp hn).2.1
    have hm:i∈recordSlots t:=(actualWickRecordSlots w t ht).mem_iff.mpr hi
    rcases List.mem_append.mp hm with hm|hm
    · exact hm
    · exfalso
      unfold pairEndpoints at hm
      obtain ⟨p,hp,hm⟩:=List.mem_flatMap.mp hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with hm|hm
      · have hs:=actualRecordSend (Function.Embedding.refl S) t.pairs hn' p.1 p.2 hp
        rw [←hm,he] at hs
        contradiction
      · have hs:=actualRecordAccept (Function.Embedding.refl S) t.pairs hn' p.1 p.2 hp
        rw [←hm,he] at hs
        contradiction

theorem actualDecoratedOpenList (w:List S)(hw:w.Pairwise (·<·))(t:WickRecord S)(ht:t∈actualWickRecords w):
    w.filter (actualDecorationOpen (actualRecordDecoration (Function.Embedding.refl S) t.pairs))=t.opens:=by
  have hn:w.Nodup:=hw.imp (fun h=>ne_of_lt h)
  apply eqOrderedListsOfSameMembers id _ _ (hw.sublist List.filter_sublist)
    (hw.sublist (actualWickOpenSublist w t ht))
  intro i
  rw [List.mem_filter,actualDecorationOpenRead]
  exact ⟨fun h=>(actualRecordOpenFromDecoration w hn t ht i h.1).mpr h.2,
    fun h=>⟨actualOpenInInput w t ht i h,
      (actualRecordOpenFromDecoration w hn t ht i (actualOpenInInput w t ht i h)).mp h⟩⟩

theorem actualDecoratedPairList (w:List S)(hw:w.Pairwise (·<·))(t:WickRecord S)(ht:t∈actualWickRecords w):
    w.filterMap (actualDecorationPair (actualRecordDecoration (Function.Embedding.refl S) t.pairs))=t.pairs:=by
  let D:=actualRecordDecoration (Function.Embedding.refl S) t.pairs
  have hn:w.Nodup:=hw.imp (fun h=>ne_of_lt h)
  have hs:(w.filterMap (actualDecorationPair D)).Pairwise (fun p q=>p.1<q.1):=by
    apply hw.filterMap
    intro i j hij p hp q hq
    rw [((actualDecorationPairRead D i p).mp hp).1,((actualDecorationPairRead D j q).mp hq).1]
    exact hij
  apply eqOrderedListsOfSameMembers (fun p:S×S=>p.1) _ _ hs (actualWickPairSorted w hw t ht)
  intro p
  constructor
  · intro hp
    obtain ⟨i,_,he⟩:=List.mem_filterMap.mp hp
    have hh:=(actualDecorationPairRead D i p).mp he
    have hsend:actualRecordDecoration (Function.Embedding.refl S) t.pairs p.1=.send p.2:=by
      rw [hh.1]; exact hh.2
    exact (actualPairExistsFromDecoration w hn t ht p.1 p.2).mpr hsend
  · intro hp
    refine List.mem_filterMap.mpr ⟨p.1,?_,?_⟩
    · exact (actualWickRecordSlots w t ht).mem_iff.mp (List.mem_append_right _
        (actualPairEndpointMem p t.pairs hp).1)
    · exact (actualDecorationPairRead D p.1 p).mpr ⟨rfl,
        (actualPairExistsFromDecoration w hn t ht p.1 p.2).mp hp⟩

local notation "Q0" => (0:QuadraticForm ℂ V)
local notation "Ext" => CliffordAlgebra Q0

def actualSlotKernel (D:S→ActualJoinedDecoration432 S)(u:S→V)(c:S→S→ℂ)(i:S):Ext:=
  match D i with
  | .openSlot=>ι Q0 (u i)
  | .send j=>algebraMap ℂ Ext (c i j)
  | .accept=>1

omit [LinearOrder S] in
theorem actualDecoratedProduct (D:S→ActualJoinedDecoration432 S)(u:S→V)(c:S→S→ℂ)(w:List S):
    (w.map (actualSlotKernel D u c)).prod=
      pairProduct c (w.filterMap (actualDecorationPair D)) •
        openProduct u (w.filter (actualDecorationOpen D)):=by
  induction w with
  | nil=>simp [pairProduct,openProduct]
  | cons i w ih=>
    have base := ih
    simp only [List.map_cons,List.prod_cons]
    rw [base]
    cases h:D i with
    | openSlot=>
      simp [actualSlotKernel,h,actualDecorationPair,actualDecorationOpen,openProduct]
    | send j=>
      have hp:actualDecorationPair D i=some (i,j):=by simp [actualDecorationPair,h]
      have ho:actualDecorationOpen D i=false:=by simp [actualDecorationOpen,h]
      rw [List.filterMap_cons_some hp,List.filter_cons_of_neg (by simp [ho])]
      simp [actualSlotKernel,h,pairProduct,Algebra.algebraMap_eq_smul_one,smul_smul,mul_comm]
    | accept=>simp [actualSlotKernel,h,actualDecorationPair,actualDecorationOpen]

theorem actualWickRecordSlotProduct (w:List S)(hw:w.Pairwise (·<·))(t:WickRecord S)(ht:t∈actualWickRecords w)
    (u:S→V)(c:S→S→ℂ):
    evaluateRecord u c t=
      t.sign • (w.map (actualSlotKernel (actualRecordDecoration (Function.Embedding.refl S) t.pairs) u c)).prod:=by
  rw [actualDecoratedProduct,actualDecoratedOpenList w hw t ht,actualDecoratedPairList w hw t ht,smul_smul]
  rfl

end
end XuGap.ActualWickDecorationLists851
#print axioms XuGap.ActualWickDecorationLists851.actualDecorationPairRead
#print axioms XuGap.ActualWickDecorationLists851.actualDecorationOpenRead
#print axioms XuGap.ActualWickDecorationLists851.actualRecordOpenFromDecoration
#print axioms XuGap.ActualWickDecorationLists851.actualDecoratedOpenList
#print axioms XuGap.ActualWickDecorationLists851.actualDecoratedPairList
#print axioms XuGap.ActualWickDecorationLists851.actualDecoratedProduct
#print axioms XuGap.ActualWickDecorationLists851.actualWickRecordSlotProduct
