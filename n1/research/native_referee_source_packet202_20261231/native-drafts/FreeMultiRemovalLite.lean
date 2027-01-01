import FreeModeLaplaceLite
import Lean.Elab.Tactic.Omega

/-! Iterate exact open-wave deletion. Slot order is explicit:
the first selected contraction is the first column, subsequent
contractions remove the remaining first column. The normal
insertion receiver supplies left creator order as written and right
annihilators in reverse. -/
namespace FreeMultiRemovalLite
open scoped BigOperators
open MeasureTheory FreeModeLaplaceLite
noncomputable section

variable {A U : Type*}
def deleteLeg (l : List A) (j : Fin l.length) : List A :=
  l.take j.val ++ l.drop (j.val+1)

def rowSign (odd : Bool) (j : ℕ) : ℂ := if odd then (-1:ℂ)^j else 1

/-- Contract ordered selected legs, without choosing a permutation
of the remaining particles or introducing a factorial. -/
def remove (odd : Bool) (K : A → U → ℂ) (l : List A) (u : U) :
    List (ℂ × List A) :=
  List.ofFn fun j : Fin l.length =>
    (rowSign odd j.val * K (l.get j) u, deleteLeg l j)

def removeSequence (odd : Bool) (K : A → U → ℂ) :
    List U → List A → List (ℂ × List A)
  | [],l => [(1,l)]
  | u::us,l =>
    ((remove odd K l u).map fun c =>
      (removeSequence odd K us c.2).map fun d => (c.1*d.1,d.2)).flatten

def contractSequence (odd : Bool) (K : A → U → ℂ) :
    List U → List A → (List A → ℂ) → ℂ
  | [],l,f=>f l
  | u::us,l,f=>∑ j:Fin l.length,
      rowSign odd j.val * K (l.get j) u *
        contractSequence odd K us (deleteLeg l j) f

theorem contractSequence_expand (odd : Bool) (K : A → U → ℂ)
    (us : List U) (l : List A) (f : List A → ℂ) :
    contractSequence odd K us l f =
      ((removeSequence odd K us l).map fun q=>q.1*f q.2).sum := by
  induction us generalizing l with
  | nil=>simp[contractSequence,removeSequence]
  | cons u us ih=>
    unfold contractSequence removeSequence remove
    simp only[List.map_flatten,List.sum_flatten,List.map_map,Function.comp_apply,List.map_ofFn,List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro j _
    rw[ih]
    simp only[List.map_map,Function.comp_apply,mul_assoc]
    rw[←List.sum_map_mul_left]

theorem deleteLeg_length (l : List A) (j : Fin l.length) :
    (deleteLeg l j).length = l.length-1 := by
  simp[deleteLeg,List.length_take,List.length_drop]
  omega

theorem deleteLeg_length_lt (l : List A) (j : Fin l.length) :
    (deleteLeg l j).length < l.length := by
  rw[deleteLeg_length];omega

/-- Actual list deletion is the order-preserving Fin.succAbove map
used in the determinant/permanent minor, not the swap-with-last
convention (which would change the CAR sign). -/
theorem deleteLeg_get {l : List A} {n : ℕ} (h : l.length=n+1)
    (j : Fin (n+1)) (i : Fin n) :
    (deleteLeg l (Fin.cast h.symm j)).get
      (Fin.cast (by rw[deleteLeg_length,h];omega) i)=
      l.get (Fin.cast h.symm (j.succAbove i)) := by
  have hj : j.val<n+1 := j.isLt
  by_cases hi:i.val<j.val
  · simp[deleteLeg,List.get_append_left,List.get_take,Fin.succAbove_of_castSucc_lt,hi,
      List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  · simp[deleteLeg,List.get_append_right,List.get_drop,Fin.succAbove_of_le_castSucc,hi,
      List.length_take,Nat.min_eq_left(Nat.le_of_lt hj)]
    congr 1;omega

#print axioms FreeMultiRemovalLite.contractSequence_expand
#print axioms FreeMultiRemovalLite.deleteLeg_get
end
end FreeMultiRemovalLite
