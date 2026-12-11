import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace D06SelectorWard159

theorem centered_product (b₀ b₁ c₀ c₁ : ℚ) :
    b₁*c₁-b₀*c₀ = ((b₁+b₀)/2)*(c₁-c₀)
      +(b₁-b₀)*((c₁+c₀)/2) := by ring

theorem centered_stencil (r dr db ddb q : ℚ) :
    (r-q*dr/2)*(q*db-q^2*ddb/2)+(r+q*dr/2)*(q*db+q^2*ddb/2)
      = 2*q*r*db+q^3*dr*ddb/2 := by ring

theorem swap_pair (c p f : ℚ) :
    c*p*f+c*p*(-f) = 0 := by ring

theorem swap_sum {α : Type*} [Fintype α] (w : α ≃ α) (f : α → ℚ)
    (h : ∀ p, f (w p) = -f p) : (∑ p, f p) = 0 := by
  have hw : (∑ p, f (w p)) = ∑ p, f p := Equiv.sum_comp w f
  simp only [h, Finset.sum_neg_distrib] at hw
  linarith

theorem action_vs_comoving (dot r b₁ b₂ g₁ g₂ : ℚ)
    (h : dot = b₁+b₂-r) :
    (-b₁+g₁)+(-b₂+g₂) = -dot-r+g₁+g₂ := by linarith

theorem shell_tube_price :
    -(2:ℚ)+8/5+1/2=1/10 ∧
    -(2:ℚ)+8/5+2*(1-1/5-1/2)=1/5 := by norm_num

theorem small_shell_price :
    -(2:ℚ)+8/5+2*(1-1/5)=6/5 ∧
    -(2:ℚ)+8/5+6*(1+1/5)=34/5 := by norm_num

#print axioms centered_product
#print axioms centered_stencil
#print axioms swap_pair
#print axioms swap_sum
#print axioms action_vs_comoving
#print axioms shell_tube_price
#print axioms small_shell_price

end D06SelectorWard159
