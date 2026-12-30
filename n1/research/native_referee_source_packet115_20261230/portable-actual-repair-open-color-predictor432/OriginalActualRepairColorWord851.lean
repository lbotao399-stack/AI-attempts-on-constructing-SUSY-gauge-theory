import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! Literal original four-color insertion deletion weights. Deletion
roster is a LIST of positions, so equal deleted words retain their
own multiplicity, exactly the original (118.3) law. -/
namespace XuGap.ActualRepairColorWord851
abbrev Color:=Fin 4

def Proper : List Color→Prop
 | []=>True
 | a::w=> (∀b,w.head?=some b→a≠b) ∧ Proper w

def properDec : (w:List Color)→Decidable (Proper w)
 | []=>isTrue trivial
 | a::[]=>isTrue ⟨fun _ h=>by simp at h,trivial⟩
 | a::b::w=>by
   have h:Proper (a::b::w)↔a≠b ∧ Proper (b::w):=by simp [Proper]
   letI:=properDec (b::w)
   exact decidable_of_iff (a≠b ∧ Proper (b::w)) h.symm
instance (w:List Color):Decidable (Proper w):=properDec w

theorem proper_cons_cons (a b:Color)(w:List Color):
    Proper (a::b::w)↔a≠b ∧ Proper (b::w):=by simp [Proper]

theorem properTail (a:Color)(w:List Color)(h:Proper (a::w)):Proper w:=h.2

def deletions : List Color→List (List Color)
 | []=>[]
 | a::w=>w::(deletions w).map (List.cons a)

theorem deletionLength (w y:List Color)(hy:y∈deletions w):y.length+1=w.length:=by
  induction w generalizing y with
  | nil=>simp [deletions] at hy
  | cons a w ih=>
    simp only [deletions,List.mem_cons,List.mem_map] at hy
    rcases hy with rfl|⟨z,hz,rfl⟩
    · simp
    · have h:=ih z hz
      simp
      omega

noncomputable def B (w:List Color):ℕ:=
  if w=[] then 1 else if Proper w then
    (deletions w).attach.map (fun y=>B y.val) |>.sum
  else 0
termination_by w.length
decreasing_by have h:=deletionLength w _ y.property; omega

theorem Bempty:B []=1:=by rw [B]; simp

theorem Bbad (w:List Color)(h:¬Proper w):B w=0:=by
  rw [B]
  have hn:w≠[]:=by intro he; subst w; exact h trivial
  rw [if_neg hn,if_neg h]

theorem Brec (a:Color)(w:List Color)(h:Proper (a::w)):
    B (a::w)=B w+((deletions w).map (fun y=>B (a::y))).sum:=by
  rw [B]
  simp only [List.cons_ne_nil,if_false,if_pos h]
  rw [List.attach_map_val]
  simp [deletions,List.map_map,Function.comp_def]

theorem Bsingle (a:Color):B [a]=1:=by
  have h:Proper [a]:=by simp [Proper]
  rw [Brec a [] h]
  simp [deletions,Bempty]

end XuGap.ActualRepairColorWord851
#print axioms XuGap.ActualRepairColorWord851.deletionLength
#print axioms XuGap.ActualRepairColorWord851.Brec
#print axioms XuGap.ActualRepairColorWord851.Bbad
