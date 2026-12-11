import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace D06HorzShearPrice158

def clover (x y : Int) : List (Int × Int) :=
  [(x-1,y-1),(x,y-1),(x-1,y),(x,y)]

def nuEdges (p : Int × Int) : List (Int × Int) :=
  [p,(p.1+1,p.2)]

def readsPivot (x y : Int) : Nat :=
  (((clover x y).flatMap nuEdges).filter (· == ((-1 : Int),(-1 : Int)))).length

theorem exclusive_off_plaquette_link :
    readsPivot 0 0 = 1 ∧ readsPivot 1 0 = 0 ∧
    readsPivot 0 1 = 0 ∧ readsPivot 1 1 = 0 ∧
    ((nuEdges (0,0)).filter (· == ((-1 : Int),(-1 : Int)))).length = 0 := by
  decide

theorem imaginary_direction_fraction {u v : ℚ} (h : u ≤ v / 4) :
    3*v/4 ≤ v-u := by linarith

theorem held_gradient_price (e z : ℚ) :
    (e*z/8)^2 = (e^2/256)*(4*z^2) := by ring

theorem available_price_not_paid :
    ((-6 : ℚ)+41/60 = -319/60) ∧
    ((-6 : ℚ)+41/60+4 = -79/60) := by norm_num

theorem tilting_comparison_center {c v l : ℚ} (hc : 0 ≤ c) (h : v ≤ l) :
    c*v ≤ c*l := mul_le_mul_of_nonneg_left h hc

#print axioms exclusive_off_plaquette_link
#print axioms imaginary_direction_fraction
#print axioms held_gradient_price
#print axioms available_price_not_paid
#print axioms tilting_comparison_center

end D06HorzShearPrice158
