import XuGap.LineRotation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Ordered paired field and singleton alternatives

The factor −s changes a two-field coefficient to the prescribed
signed source coefficient. The copy formulas retain every label.
-/

variable {n : ℕ}

def Line.put (l : Line n) : Acting (Slot n) :=
  (-l.sign) • (centered charge (partner l.row) * centered charge l.row)

theorem Line.put_apply (l : Line n) (a : Bra (Slot n)) :
    l.put a = (-l.sign) • centered charge (partner l.row) (centered charge l.row a) := rfl

theorem paired_eval (l : Line n) (F : Twins (Slot n)) (a b : Bra (Slot n)) :
    pairedWord l F a b = F (l.put a) b + F a (l.put b) := by
  rw [pairedWord,along,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    LinearMap.add_apply,LinearMap.add_apply,LinearMap.add_apply]
  have t (u v : Test (Slot n)) :
      (secondX charge u * secondX charge v) F a b =
       F a (centered charge v (centered charge u b)) :=
    other_other _ _ _ _ _
  rw [t,Line.put_apply,Line.put_apply,map_smul,LinearMap.smul_apply,map_smul,smul_add]
  rfl

theorem split_eval (l : Line n) (F : Twins (Slot n)) (a b : Bra (Slot n)) (t : ℂ)
    (h : parity a = t • a) :
    splitWord l F a b = t *
      (F (centered charge l.row a) (centered charge (partner l.row) b) -
       F (centered charge (partner l.row) a) (centered charge l.row b)) := by
  change -(F (centered charge (partner l.row) (parity a)) (centered charge l.row b) +
    F (parity (centered charge l.row a)) (centered charge (partner l.row) b)) = _
  rw [parity_centered,h,map_smul,map_smul,map_smul,map_neg,map_smul,LinearMap.neg_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

def allPaired (l : List (Line n)) (F : Twins (Slot n)) : Twins (Slot n) :=
  (l.map pairedWord).prod F

def allSplit (l : List (Line n)) (F : Twins (Slot n)) : Twins (Slot n) :=
  (l.map splitWord).prod F

theorem allPaired_cons (x : Line n) (l : List (Line n)) (F : Twins (Slot n)) :
    allPaired (x::l) F = pairedWord x (allPaired l F) := rfl

theorem allSplit_cons (x : Line n) (l : List (Line n)) (F : Twins (Slot n)) :
    allSplit (x::l) F = splitWord x (allSplit l F) := rfl

#print axioms XuGap.OriginalMeasure.Occupied.Line.put_apply
#print axioms XuGap.OriginalMeasure.Occupied.paired_eval
#print axioms XuGap.OriginalMeasure.Occupied.split_eval
#print axioms XuGap.OriginalMeasure.Occupied.allPaired_cons
#print axioms XuGap.OriginalMeasure.Occupied.allSplit_cons

end XuGap.OriginalMeasure.Occupied
