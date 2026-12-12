import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Exact finite scalar algebra supporting the common-mask comparison. -/
namespace D06SharedTreeMasks162

theorem covered_if_held_avoids_edit (tree held bridges : Prop)
    (h₁ : tree → held ∨ bridges) :
    tree → ¬(¬held ∧ ¬bridges) := by
  intro ht he
  rcases h₁ ht with hh | hb
  · exact he.1 hh
  · exact he.2 hb

theorem three_of_four_average (a b c d : ℚ) :
    ((a+b+c)/3 + (a+b+d)/3 + (a+c+d)/3 + (b+c+d)/3)/4
      = (a+b+c+d)/4 := by ring

theorem pair_grad_diagonal (z a b : ℚ) :
    (-a+z*b)+(-b+z*a)=(z-1)*(a+b) ∧
    (-a+z*b)-(-b+z*a)=(-1-z)*(a-b) := by
  constructor <;> ring

theorem first_slot_energy_threshold (A B η : ℚ)
    (hb : 0 ≤ B) (hs : A+B ≤ η) : A ≤ η := by linarith

theorem resolvent_cauchy_stage (E G τ : ℚ)
    (hτ : 0 < τ) (h : G / 2 ≤ E) :
    (G+τ)/2 ≤ E+τ := by linarith

theorem sparse_deleted_rank (N : ℕ) (h : 0 < N) :
    (N:ℚ)^3 / (N:ℚ)^4 = 1 / (N:ℚ) := by
  have hn : (N:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h)
  rw [show (N:ℚ)^4 = (N:ℚ)^3 * (N:ℚ) by ring, div_mul_eq_div_div, div_self (pow_ne_zero _ hn)]

theorem shared_tree_physical_prices :
    (4:ℚ)/3 / 2 - (2:ℚ)/5 = 4/15 ∧
    (2:ℚ)-2/5 = 8/5 := by norm_num

#print axioms covered_if_held_avoids_edit
#print axioms three_of_four_average
#print axioms pair_grad_diagonal
#print axioms first_slot_energy_threshold
#print axioms resolvent_cauchy_stage
#print axioms sparse_deleted_rank
#print axioms shared_tree_physical_prices
end D06SharedTreeMasks162
