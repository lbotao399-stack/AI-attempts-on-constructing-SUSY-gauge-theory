import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

noncomputable section
namespace Step17Source.Occupied.Marked

abbrev ActualLaurentPhysicalMomentum432 := Fin 4→ℤ

/-- Original last-independent/dependent momentum swap at n=3:
(z1,z2) to (z1,z3), z2=(z1 z3)^-1 coordinatewise.
The exact induced Laurent exponent map is an involution, NOT
a shortest-image operation in a finite period. -/
def actualLaurentC3Swap432 :
    (Fin 2→ActualLaurentPhysicalMomentum432) ≃
      (Fin 2→ActualLaurentPhysicalMomentum432) where
  toFun n:=![n 0-n 1,-n 1]
  invFun n:=![n 0-n 1,-n 1]
  left_inv n:=by
    funext i
    fin_cases i <;> simp <;> abel
  right_inv n:=by
    funext i
    fin_cases i <;> simp <;> abel

/-- Original dependent fourth-momentum lift coordinate
swap (z1,z2,z3) to (z1,z2,z4). Retain the actual integral
lifted exponent in every physical coordinate. -/
def actualLaurentC4Swap432 :
    (Fin 3→ActualLaurentPhysicalMomentum432) ≃
      (Fin 3→ActualLaurentPhysicalMomentum432) where
  toFun n:=![n 0-n 2,n 1-n 2,-n 2]
  invFun n:=![n 0-n 2,n 1-n 2,-n 2]
  left_inv n:=by
    funext i
    fin_cases i <;> simp <;> abel
  right_inv n:=by
    funext i
    fin_cases i <;> simp <;> abel

/-- Actual physical momentum group reindex evaluated on
the independent integer phase exponents (bilinear pairing).
The relation is exact at every coordinate independently. -/
theorem actualLaurentC4SwapPhase432 (a b c p q r:ℤ):
    a*p+b*q+c*(-p-q-r)=(a-c)*p+(b-c)*q+(-c)*r:=by ring

theorem actualLaurentC3SwapPhase432 (a b p q:ℤ):
    a*p+b*(-p-q)=(a-b)*p+(-b)*q:=by ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualLaurentC3Swap432
#print axioms Step17Source.Occupied.Marked.actualLaurentC4Swap432
#print axioms Step17Source.Occupied.Marked.actualLaurentC4SwapPhase432
#print axioms Step17Source.Occupied.Marked.actualLaurentC3SwapPhase432
