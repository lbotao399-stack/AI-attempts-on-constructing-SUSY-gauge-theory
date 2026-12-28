import XuGap.PairRows
import XuGap.PartnerRead

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Complete paired slots commute, square to zero and have real values
-/

variable {n : ℕ}

theorem Line.comm_field (x : Line n) (u : Test (Slot n)) (a : Bra (Slot n)) :
    x.put (centered charge u a) = centered charge u (x.put a) := by
  rw [Line.put_apply,Line.put_apply,centered_anti charge_transpose x.row u,
    map_neg,centered_anti charge_transpose (partner x.row) u,neg_neg,map_smul]

theorem Line.comm (x y : Line n) (a : Bra (Slot n)) :
    x.put (y.put a) = y.put (x.put a) := by
  rw [Line.put_apply y,Line.put_apply y,map_smul,x.comm_field,x.comm_field]

theorem Line.nilpotent (x : Line n) (a : Bra (Slot n)) :
    x.put (x.put a) = 0 := by
  rw [Line.put_apply x,Line.put_apply x,map_smul,map_smul,
    centered_anti charge_transpose x.row (partner x.row),centered_repeat charge_transpose,
    map_zero,neg_zero,map_zero,smul_zero,smul_zero]

theorem Mates.pair {a b : Bra (Slot n)} (h : Mates a b) (x : Line n) :
    Mates (x.put a) (x.put b) := by
  have t := ((h.center x.row).center (partner x.row)).smul (-x.sign)
  rw [partner_twice,map_neg (centered charge),LinearMap.neg_apply,centered_anti charge_transpose x.row
    (partner x.row),neg_neg,map_neg,x.real] at t
  exact t

def pairedBra : List (Line n) → Bra (Slot n)
  | [] => 1
  | x::xs => x.put (pairedBra xs)

theorem pairedBra_cons (x : Line n) (xs : List (Line n)) :
    pairedBra (x::xs) = x.put (pairedBra xs) := rfl

theorem pairedBra_perm {l k : List (Line n)} (p : l.Perm k) :
    pairedBra l = pairedBra k := by
  induction p with
  | nil => rfl
  | cons x _ h => rw [pairedBra_cons,pairedBra_cons,h]
  | swap x y l => exact y.comm x _
  | trans _ _ h k => exact h.trans k

theorem pairedBra_mates (l : List (Line n)) : Mates (pairedBra l) (pairedBra l) := by
  induction l with
  | nil => exact Mates.unit
  | cons x _ ih => exact ih.pair x

variable [NeZero n] {β : ℝ} {U : Config n}

def pairedValue (U : Config n) (l : List (Line n)) : ℝ := (original U (pairedBra l)).re

theorem value_cast (e : Even n) (ha : gaugeDensity β U ≠ 0) (l : List (Line n)) :
    (pairedValue U l : ℂ) = original U (pairedBra l) := by
  have t := ((pairedBra_mates l).evaluate e ha).symm
  exact Complex.conj_eq_iff_re.mp t

theorem value_perm (U : Config n) {l k : List (Line n)} (p : l.Perm k) :
    pairedValue U l = pairedValue U k := by rw [pairedValue,pairedValue,pairedBra_perm p]

theorem value_twice (U : Config n) (x : Line n) (l : List (Line n)) :
    pairedValue U (x::x::l) = 0 := by
  rw [pairedValue,pairedBra_cons,pairedBra_cons,x.nilpotent,map_zero,Complex.zero_re]

#print axioms XuGap.OriginalMeasure.Occupied.Line.comm_field
#print axioms XuGap.OriginalMeasure.Occupied.Line.comm
#print axioms XuGap.OriginalMeasure.Occupied.Line.nilpotent
#print axioms XuGap.OriginalMeasure.Occupied.Mates.pair
#print axioms XuGap.OriginalMeasure.Occupied.pairedBra_cons
#print axioms XuGap.OriginalMeasure.Occupied.pairedBra_perm
#print axioms XuGap.OriginalMeasure.Occupied.pairedBra_mates
#print axioms XuGap.OriginalMeasure.Occupied.value_cast
#print axioms XuGap.OriginalMeasure.Occupied.value_perm
#print axioms XuGap.OriginalMeasure.Occupied.value_twice

end XuGap.OriginalMeasure.Occupied
