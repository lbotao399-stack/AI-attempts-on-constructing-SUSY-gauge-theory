import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace D06GuardedMoving160

/-- Three proper sign changes preserving axis j (the second coordinate). -/
def c₁ (x : Bool × Bool × Bool × Bool) : Bool := x.1 ^^ x.2.2.1
def c₂ (x : Bool × Bool × Bool × Bool) : Bool := x.1 ^^ x.2.2.2
def c₃ (x : Bool × Bool × Bool × Bool) : Bool := x.2.2.1 ^^ x.2.2.2

/-- The nonzero characters of a possible quadratic moving coefficient. -/
theorem proper_character (i j l m : Bool) (h₁ : c₁ (i,j,l,m) = true)
    (h₂ : c₂ (i,j,l,m) = true) (h₃ : c₃ (i,j,l,m) = false) :
    (i = true ∧ l = false ∧ m = false) ∨
    (i = false ∧ l = true ∧ m = true) := by
  cases i <;> cases l <;> cases m <;> simp_all [c₁,c₂,c₃]

theorem quarter_turn_complement_zero (u v c : ℚ)
    (h : ∀ x y : ℚ, u*x^2 + v*y^2 + c*x*y = u*(-y)^2 + v*x^2 + c*(-y)*x) :
    c = 0 := by
  have q := h 1 1
  norm_num at q
  linarith

theorem swap_even_quad (g x y : ℚ) :
    g*x*y + (-g)*y*x = 0 := by ring

theorem bare_motion_price :
    -(12:ℚ)/5 + 4*(1+1/5-11/20) = 1/5 ∧
    -(12:ℚ)/5 + 2*(1-1/5)+2*(1+1/5-11/20) = 1/2 := by norm_num

theorem bare_sharp_prices :
    -(2:ℚ)/5+9/20=1/20 ∧
    -(12:ℚ)/5+2*(1-1/5)+2*(1+1/5-11/20)-9/20=1/20 ∧
    -(2:ℚ)/5+2*(1-1/5-9/20)=3/10 := by norm_num

theorem bond_motion_common_prices :
    2*((21:ℚ)/40-17/40)=1/5 ∧
    -(12:ℚ)/5 + 4*(1+1/5-21/40) - 1/10=1/5 ∧
    -(12:ℚ)/5 + 2*(1-1/5) + 2*(1+1/5-21/40) - 1/10 - 43/100=1/50 := by norm_num

#print axioms proper_character
#print axioms quarter_turn_complement_zero
#print axioms swap_even_quad
#print axioms bare_motion_price
#print axioms bare_sharp_prices
#print axioms bond_motion_common_prices
end D06GuardedMoving160
