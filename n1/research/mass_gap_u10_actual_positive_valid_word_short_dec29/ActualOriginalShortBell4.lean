import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
namespace XuGap
set_option maxHeartbeats 2000000
/-- Canonically numbered blocks of a four-labelled partition in
increasing order of first occurrence (restricted-growth strings). -/
def actualShortPartitionCode4 (f:Fin 4→Fin 4):Bool:=
  decide (f 0=0∧(f 1).val≤(f 0).val+1∧
    (f 2).val≤max (f 0).val (f 1).val+1∧
    (f 3).val≤max (max (f 0).val (f 1).val) (f 2).val+1)
theorem actualShortPartitionCount4:
    (Finset.univ.filter (fun f:Fin 4→Fin 4=>actualShortPartitionCode4 f=true)).card=15:=by decide
#print axioms actualShortPartitionCount4
end XuGap
