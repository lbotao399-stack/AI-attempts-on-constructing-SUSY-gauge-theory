import OriginalActualRepairColorWord851
import Mathlib.Tactic

/-! Exact positional-word append/deletion and forbidden-color
boundary bookkeeping for the original four-color gap identity. -/
namespace XuGap.ActualRepairColorWord851
open scoped BigOperators
noncomputable section

theorem deletionsAppend (x y:List Color):
    deletions (x++y)=(deletions x).map (fun z=>z++y) ++
      (deletions y).map (fun z=>x++z):=by
  induction x with
  | nil=>simp [deletions]
  | cons a x ih=>
    simp [deletions,ih,List.map_append,List.map_map,Function.comp_def]

theorem deletionsLast (x:List Color)(a:Color):
    deletions (x++[a])=(deletions x).map (fun z=>z++[a]) ++ [x]:=by
  simp [deletionsAppend,deletions]

theorem BwholeRec (w:List Color)(hn:w≠[])(h:Proper w):
    B w=((deletions w).map B).sum:=by
  rw [B,if_neg hn,if_pos h,List.attach_map_val]

theorem properAppendRight (x y:List Color)(h:Proper (x++y)):Proper y:=by
  induction x with
  | nil=>exact h
  | cons a x ih=>exact ih (properTail a (x++y) h)

theorem properAppendLeft (x y:List Color)(h:Proper (x++y)):Proper x:=by
  induction x with
  | nil=>trivial
  | cons a x ih=>
    cases x with
    | nil=>simp [Proper]
    | cons b x=>
      apply (proper_cons_cons a b x).mpr
      have hy:(a::b::x)++y=a::b::(x++y):=rfl
      rw [hy] at h
      have hh: a≠b ∧ Proper (b::(x++y)):=(proper_cons_cons a b _).mp h
      exact ⟨hh.1,ih hh.2⟩

theorem duplicateBoundaryLeft (x y:List Color)(a:Color):
    B (x++a::a::y)=0:=by
  apply Bbad
  intro h
  exact ((proper_cons_cons a a y).mp (properAppendRight x (a::a::y) h)).1 rfl

theorem properGapCons (x y:List Color)(a b:Color):
    Proper ((x++[a])++b::y) ↔ Proper (x++[a]) ∧ Proper (b::y) ∧ a≠b:=by
  induction x with
  | nil=>simp [proper_cons_cons,Proper,and_comm]
  | cons c x ih=>
    cases x with
    | nil=>simp [proper_cons_cons,Proper,and_comm,and_left_comm]
    | cons d x=>
      simp only [List.cons_append,proper_cons_cons] at *
      rw [ih]
      tauto

theorem properInteriorGap (x y:List Color)(a b c:Color):
    Proper ((x++[a])++b::c::y) ↔ Proper (x++[a]) ∧ Proper (c::y) ∧ a≠b ∧ b≠c:=by
  rw [properGapCons,proper_cons_cons]
  tauto

end
end XuGap.ActualRepairColorWord851
#print axioms XuGap.ActualRepairColorWord851.deletionsAppend
#print axioms XuGap.ActualRepairColorWord851.BwholeRec
#print axioms XuGap.ActualRepairColorWord851.duplicateBoundaryLeft
#print axioms XuGap.ActualRepairColorWord851.properInteriorGap
