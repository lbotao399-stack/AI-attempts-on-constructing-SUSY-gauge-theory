import OriginalActualRepairColorGapList851
import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-! Actual positional deletion under reversal, not an assumption of
uniform proper coloring. Supplies exact open endpoint symmetry. -/
namespace XuGap.ActualRepairColorWord851
noncomputable section

theorem properChain (w:List Color):Proper w ↔ w.IsChain (·≠·):=by
  induction w with
  | nil=>simp [Proper]
  | cons a w ih=>
    cases w with
    | nil=>simp [Proper]
    | cons b w=>rw [proper_cons_cons,List.isChain_cons_cons,ih]

theorem properReverse (w:List Color):Proper w.reverse ↔ Proper w:=by
  rw [properChain,properChain,List.isChain_reverse]
  have he : (fun a b:Color=>b≠a)=(fun a b:Color=>a≠b):=by
    funext a b
    exact propext ne_comm
  rw [he]

theorem deletionsReverse (w:List Color):
    deletions w.reverse=((deletions w).map List.reverse).reverse:=by
  induction w with
  | nil=>rfl
  | cons a w ih=>
    rw [List.reverse_cons,deletionsLast,ih]
    simp [deletions,List.map_map,Function.comp_def,List.reverse_cons,List.map_reverse]

theorem BReverse (w:List Color):B w.reverse=B w:=by
  induction hn:w.length using Nat.strong_induction_on generalizing w with
  | h n ih=>
    by_cases he:w=[]
    · subst w; rfl
    · by_cases hp:Proper w
      · have hrev:Proper w.reverse:=(properReverse w).2 hp
        have hne:w.reverse≠[]:=by simpa using he
        rw [BwholeRec w.reverse hne hrev,BwholeRec w he hp,deletionsReverse,List.map_reverse,List.sum_reverse,
          List.map_map]
        congr 1
        apply List.map_congr_left
        intro y hy
        have hh:=deletionLength w y hy
        exact ih y.length (by omega) y rfl
      · rw [Bbad w hp,Bbad w.reverse (fun h=>hp ((properReverse w).1 h))]

end
end XuGap.ActualRepairColorWord851
#print axioms XuGap.ActualRepairColorWord851.properReverse
#print axioms XuGap.ActualRepairColorWord851.deletionsReverse
#print axioms XuGap.ActualRepairColorWord851.BReverse
