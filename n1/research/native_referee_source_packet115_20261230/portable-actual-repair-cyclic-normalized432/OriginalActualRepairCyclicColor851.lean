import OriginalActualRepairColorGapIdentity851
import Mathlib.Tactic

/-! Literal original cyclic four-color deletion law. The actual
positional list counts repeated deleted words with multiplicity.
Cyclic rotation is proved from the recursive weight, not postulated. -/
namespace XuGap.ActualRepairColorWord851
open scoped BigOperators
noncomputable section

def CProper : List Color→Prop
 | []=>False
 | a::w=>Proper ((a::w)++[a])

instance (w:List Color):Decidable (CProper w):=by
  cases w <;> unfold CProper <;> infer_instance

theorem cyclicProperRotate (a:Color)(w:List Color):
    CProper (a::w)↔CProper (w++[a]):=by
  cases w with
  | nil=>rfl
  | cons b w=>
    change Proper (a::b::(w++[a]))↔Proper (((b::w)++[a])++[b])
    rw [proper_cons_cons,properGapCons]
    have hb:Proper [b]:=by simp [Proper]
    tauto

noncomputable def C (w:List Color):ℕ:=
  if CProper w then
    if w.length≤2 then 2 else
      (deletions w).attach |>.map (fun y=>C y.val) |>.sum
  else 0
termination_by w.length
decreasing_by have hh:=deletionLength w _ y.property; omega

theorem Cbad (w:List Color)(h:¬CProper w):C w=0:=by rw [C,if_neg h]

theorem Cbase (a b:Color):C [a,b]=if a≠b then 2 else 0:=by
  have h:CProper [a,b]↔a≠b:=by
    simp only [CProper,List.cons_append,List.nil_append,proper_cons_cons,ne_comm]
    simp [Proper]
  rw [C]
  simp [h]

theorem CwholeRec (w:List Color)(hn:2<w.length)(h:CProper w):
    C w=((deletions w).map C).sum:=by
  rw [C,if_pos h,if_neg (by omega),List.attach_map_val]

theorem Crotate (a:Color)(w:List Color):C (a::w)=C (w++[a]):=by
  induction hn:w.length using Nat.strong_induction_on generalizing w with
  | h n ih=>
    by_cases hp:CProper (a::w)
    · have hpr: CProper (w++[a]):=(cyclicProperRotate a w).mp hp
      by_cases hle: (a::w).length≤2
      · have hler:(w++[a]).length≤2:=by simpa using hle
        rw [C,if_pos hp,if_pos hle,C,if_pos hpr,if_pos hler]
      · have hl:2<(a::w).length:=by omega
        have hlr:2<(w++[a]).length:=by simpa using hl
        rw [CwholeRec _ hl hp,CwholeRec _ hlr hpr,deletionsLast]
        simp only [deletions,List.map_cons,List.sum_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def]
        rw [add_comm]
        congr 1
        apply congrArg List.sum
        apply List.map_congr_left
        intro z hz
        have hzlen:=deletionLength w z hz
        exact ih z.length (by omega) z rfl
    · rw [Cbad _ hp,Cbad _ (fun h=>hp ((cyclicProperRotate a w).mpr h))]

theorem CbadOpen (w:List Color)(h:¬Proper w):C w=0:=by
  apply Cbad
  intro hp
  cases w with
  | nil=>exact hp
  | cons a w=>exact h (properAppendLeft (a::w) [a] hp)

theorem CduplicateSeam (a:Color)(x:List Color):C (a::(x++[a]))=0:=by
  rw [Crotate]
  apply CbadOpen
  intro hp
  have h:(x++[a])++[a]=x++a::a::[]:=by simp [List.append_assoc]
  rw [h] at hp
  exact ((proper_cons_cons a a []).mp (properAppendRight x [a,a] hp)).1 rfl

theorem CduplicateHead (a:Color)(x:List Color):C (a::a::x)=0:=by
  apply CbadOpen
  intro hp
  exact ((proper_cons_cons a a x).mp hp).1 rfl

end
end XuGap.ActualRepairColorWord851
#print axioms XuGap.ActualRepairColorWord851.cyclicProperRotate
#print axioms XuGap.ActualRepairColorWord851.Cbase
#print axioms XuGap.ActualRepairColorWord851.CwholeRec
#print axioms XuGap.ActualRepairColorWord851.Crotate
#print axioms XuGap.ActualRepairColorWord851.CduplicateSeam
