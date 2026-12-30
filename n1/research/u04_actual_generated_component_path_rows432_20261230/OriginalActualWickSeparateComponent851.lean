import OriginalActualWickRecordCoverage851
import Mathlib.Tactic

/-! Exact original Regions §3 separated decorated component
factorization. For a genuine split with no cross-component
contractions, the same ordered physical Wick state factors in the
exterior algebra (before taking absolute path activities).
This does not assert independent gauge integration. -/
namespace XuGap.ActualWickSeparateComponent851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851 CliffordAlgebra
noncomputable section
variable {S V:Type*}[AddCommGroup V][Module ℂ V]
local notation "Q0" => (0:QuadraticForm ℂ V)
local notation "Ext" => CliffordAlgebra Q0

theorem actualContractOpenZero (u:S→V)(d:Module.Dual ℂ V)(w:List S)
    (hz:∀j∈w,d (u j)=0):
    contractLeft (Q:=Q0) d (openProduct u w)=0:=by
  induction w with
  | nil=>simp [openProduct]
  | cons i w ih=>
    rw [openProduct,contractLeft_ι_mul,hz i (List.mem_cons_self),ih (fun j hj=>hz j (List.mem_cons_of_mem _ hj))]
    simp

theorem actualContractWholeRecordZero (u:S→V)(c:S→S→ℂ)(d:Module.Dual ℂ V)(w:List S)
    (hz:∀j∈w,d (u j)=0):
    contractLeft (Q:=Q0) d (recordsValue u c (actualWickRecords w))=0:=by
  unfold recordsValue
  rw [map_list_sum,List.map_map]
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hv
  simp only [Function.comp_apply,evaluateRecord,map_smul]
  rw [actualContractOpenZero u d t.opens (fun j hj=>hz j (actualOpenInInput w t ht j hj)),smul_zero]

theorem actualContractWordMulRight (u:S→V)(d:Module.Dual ℂ V)(w:List S)(Y:Ext)
    (hY:contractLeft (Q:=Q0) d Y=0):
    contractLeft (Q:=Q0) d (openProduct u w*Y)=
      contractLeft (Q:=Q0) d (openProduct u w)*Y:=by
  induction w with
  | nil=>simp [openProduct,hY]
  | cons i w ih=>
    rw [openProduct, mul_assoc,contractLeft_ι_mul,ih,contractLeft_ι_mul]
    simp only [sub_mul,smul_mul_assoc,mul_assoc]

theorem actualContractRecordsMulRight (u:S→V)(c:S→S→ℂ)(d:Module.Dual ℂ V)(ts:List (WickRecord S))
    (Y:Ext)(hY:contractLeft (Q:=Q0) d Y=0):
    contractLeft (Q:=Q0) d (recordsValue u c ts*Y)=
      contractLeft (Q:=Q0) d (recordsValue u c ts)*Y:=by
  induction ts with
  | nil=>simp [recordsValue]
  | cons t ts ih=>
    simp only [recordsValue,List.map_cons,List.sum_cons,add_mul,map_add]
    change contractLeft (Q:=Q0) d (evaluateRecord u c t*Y)+
      contractLeft (Q:=Q0) d (recordsValue u c ts*Y)=
      contractLeft (Q:=Q0) d (evaluateRecord u c t)*Y+
        contractLeft (Q:=Q0) d (recordsValue u c ts)*Y
    rw [ih]
    simp [evaluateRecord,actualContractWordMulRight u d t.opens Y hY]

theorem actualWickSeparateSuffix (u:S→V)(d:S→Module.Dual ℂ V)(c:S→S→ℂ)
    (hc:∀i j,d i (u j)=c i j)(a b:List S)
    (hCross:∀i∈a,∀j∈b,c i j=0):
    actualWickState u d (a++b)=actualWickState u d a*actualWickState u d b:=by
  induction a with
  | nil=>simp [actualWickState]
  | cons i a ih=>
    have hsub:=fun p hp j hj=>hCross p (List.mem_cons_of_mem _ hp) j hj
    have hz:contractLeft (Q:=Q0) (d i) (actualWickState u d b)=0:=by
      rw [←actualWickRecordsExact u d c hc b]
      exact actualContractWholeRecordZero u c (d i) b (fun j hj=> (hc i j).trans (hCross i List.mem_cons_self j hj))
    rw [List.cons_append,actualWickState,ih hsub,actualWickState,add_mul,mul_assoc]
    have he:=actualWickRecordsExact u d c hc a
    rw [←he]
    rw [actualContractRecordsMulRight u c (d i) (actualWickRecords a) (actualWickState u d b) hz]

theorem actualSeparatedPhysicalWickOutput [DecidableEq S] (c:S→S→ℂ)(opn:S→V)(a b:List S)
    (hCross:∀i∈a,∀j∈b,c i j=0):
    recordsValue opn c (actualWickRecords (a++b))=
      recordsValue opn c (actualWickRecords a)*recordsValue opn c (actualWickRecords b):=by
  rw [←actualOccupiedOrderedWickOpen c opn (a++b),←actualOccupiedOrderedWickOpen c opn a,
    ←actualOccupiedOrderedWickOpen c opn b,
    actualWickSeparateSuffix (signedBasis S) (signedContraction S c) c (actualSignedContractionRead c) a b hCross,map_mul]

end
end XuGap.ActualWickSeparateComponent851
#print axioms XuGap.ActualWickSeparateComponent851.actualContractOpenZero
#print axioms XuGap.ActualWickSeparateComponent851.actualContractWholeRecordZero
#print axioms XuGap.ActualWickSeparateComponent851.actualContractWordMulRight
#print axioms XuGap.ActualWickSeparateComponent851.actualContractRecordsMulRight
#print axioms XuGap.ActualWickSeparateComponent851.actualWickSeparateSuffix
#print axioms XuGap.ActualWickSeparateComponent851.actualSeparatedPhysicalWickOutput
