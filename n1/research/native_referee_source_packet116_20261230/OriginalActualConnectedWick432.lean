import OriginalActualWickOrderedRecords851
import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Tactic

/-! Exact connected one-mark term of the actual Rectangular(7) ordered
Wick source. Common outgoing displacement and occupied scalar have
already been factored. Subtraction is the complete no-cross record
sum, not deletion of arbitrary terms after absolute values. -/
namespace OriginalActualConnectedWick432
open XuGap.ActualWickOrderedRecords851 CliffordAlgebra
noncomputable section
variable {S V:Type*}[AddCommGroup V][Module ℂ V]
local notation "Q0" => (0:QuadraticForm ℂ V)
local notation "Ext" => CliffordAlgebra Q0

def markCross (i:S)(t:WickRecord S):List (WickRecord S):=
  (firstContractRecords i t.opens).map (fun q=>⟨q.opens,q.pairs++t.pairs,q.sign*t.sign⟩)

def actualConnectedRecords (i:S)(w:List S):List (WickRecord S):=
  (actualWickRecords w).flatMap (markCross i)

theorem actualExtendSplit (u:S→V)(c:S→S→ℂ)(i:S)(t:WickRecord S):
    recordsValue u c (extendFirstRecord i t)=
      ι Q0 (u i)*evaluateRecord u c t+recordsValue u c (markCross i t):=by
  simp only [extendFirstRecord,markCross,recordsValue,List.map_cons,List.sum_cons]
  have h:evaluateRecord u c ⟨i::t.opens,t.pairs,t.sign⟩=
      ι Q0 (u i)*evaluateRecord u c t:=by simp [evaluateRecord,openProduct]
  rw [h]

theorem actualConnectedRecordValue (u:S→V)(c:S→S→ℂ)(i:S)(w:List S):
    recordsValue u c (actualWickRecords (i::w))-
      ι Q0 (u i)*recordsValue u c (actualWickRecords w)=
    recordsValue u c (actualConnectedRecords i w):=by
  unfold actualConnectedRecords
  rw [actualWickRecords]
  have h:∀ ts:List (WickRecord S),
    recordsValue u c (ts.flatMap (extendFirstRecord i))=
      ι Q0 (u i)*recordsValue u c ts+recordsValue u c (ts.flatMap (markCross i)):=by
    intro ts
    induction ts with
    | nil=>simp [recordsValue]
    | cons t ts ih=>
      simp only [List.flatMap_cons,recordsValue,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      change recordsValue u c (extendFirstRecord i t)+recordsValue u c (ts.flatMap (extendFirstRecord i))=_
      rw [actualExtendSplit,ih]
      simp only [recordsValue,mul_add]
      abel
  rw [h]
  abel

theorem actualFirstContract_count (i:S)(w:List S):
    (firstContractRecords i w).length=w.length:=by
  induction w with
  | nil=>rfl
  | cons j w ih=>simp [firstContractRecords,ih]

-- The exact literal 2- and 4-slot comparison record counts. They
-- do not assume distinct output slots or invert the open map.
theorem connectedTwo_count (i a b:S):(actualConnectedRecords i [a,b]).length=2:=by
  simp [actualConnectedRecords,actualWickRecords,extendFirstRecord,markCross,firstContractRecords]

theorem connectedTwo_degree (i a b:S):
    ∀ t∈actualConnectedRecords i [a,b],t.opens.length=1:=by
  simp [actualConnectedRecords,actualWickRecords,extendFirstRecord,markCross,firstContractRecords]

theorem connectedFour_openThree_count (i a b c d:S):
    ((actualConnectedRecords i [a,b,c,d]).filter (fun t=>t.opens.length=3)).length=4:=by
  simp [actualConnectedRecords,actualWickRecords,extendFirstRecord,markCross,firstContractRecords]

theorem connectedFour_openOne_count (i a b c d:S):
    ((actualConnectedRecords i [a,b,c,d]).filter (fun t=>t.opens.length=1)).length=12:=by
  simp [actualConnectedRecords,actualWickRecords,extendFirstRecord,markCross,firstContractRecords]

theorem connectedFour_total_count (i a b c d:S):
    (actualConnectedRecords i [a,b,c,d]).length=16:=by
  simp [actualConnectedRecords,actualWickRecords,extendFirstRecord,markCross,firstContractRecords]

-- The same exact subtraction on actual physical fine slots, with
-- their actual arbitrary particle/hole output vectors and contraction
-- table (including a noninjective open map).
theorem actualNativeSlotConnected {n:ℕ}
    (u:XuGap.ActualFiniteSU2OverlapU01.Slot n→V)
    (c:XuGap.ActualFiniteSU2OverlapU01.Slot n→XuGap.ActualFiniteSU2OverlapU01.Slot n→ℂ)
    (i:XuGap.ActualFiniteSU2OverlapU01.Slot n)
    (w:List (XuGap.ActualFiniteSU2OverlapU01.Slot n)):
    recordsValue u c (actualWickRecords (i::w))-
      ι Q0 (u i)*recordsValue u c (actualWickRecords w)=
    recordsValue u c (actualConnectedRecords i w):=
  actualConnectedRecordValue u c i w

end
end OriginalActualConnectedWick432
#print axioms OriginalActualConnectedWick432.actualExtendSplit
#print axioms OriginalActualConnectedWick432.actualConnectedRecordValue
#print axioms OriginalActualConnectedWick432.actualFirstContract_count
#print axioms OriginalActualConnectedWick432.connectedTwo_count
#print axioms OriginalActualConnectedWick432.connectedTwo_degree
#print axioms OriginalActualConnectedWick432.connectedFour_openThree_count
#print axioms OriginalActualConnectedWick432.connectedFour_openOne_count
#print axioms OriginalActualConnectedWick432.connectedFour_total_count
#print axioms OriginalActualConnectedWick432.actualNativeSlotConnected
