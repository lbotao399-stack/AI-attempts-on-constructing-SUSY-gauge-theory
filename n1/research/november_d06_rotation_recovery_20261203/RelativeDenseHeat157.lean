import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace D06RelativeDenseHeat157

theorem fractional_terms {ι : Type*} [Fintype ι]
    (p a : ι → ℚ) (θ : ℚ) (hp : ∀ i, p i ≤ θ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i, p i * a i) ≤ θ * (∑ i, a i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hp i) (ha i))

theorem fractional_cross_terms {ι : Type*} [Fintype ι]
    (p : ι × ι → ℚ) (d : ι → ℚ) (a : ι × ι → ℚ) (θ : ℚ)
    (h : ∀ i j, p (i,j) ≤ d i) (hd : ∀ i, d i ≤ θ)
    (ha : ∀ ij, 0 ≤ a ij) :
    (∑ ij, p ij * a ij) ≤ θ * (∑ ij, a ij) :=
  fractional_terms p a θ (fun ij => (h ij.1 ij.2).trans (hd ij.1)) ha

theorem relative_absorption (a b err θ : ℚ)
    (hθ : θ ≤ 1/2) (ha : 0 ≤ a) (h : a-b ≤ θ*a+err) :
    a ≤ 2*(b+err) := by
  have hh : θ*a ≤ (1/2)*a := mul_le_mul_of_nonneg_right hθ ha
  linarith

theorem renormalized_energy (a b err θ : ℚ)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/2) (ha : 0 ≤ a) (hr : 0 ≤ err)
    (h : a-b ≤ θ*a+err) :
    a-b ≤ 2*θ*b+2*err := by
  have hab := relative_absorption a b err θ hθ ha h
  have hm := mul_le_mul_of_nonneg_left hab hθ0
  have hre : θ*err ≤ (1/2)*err := mul_le_mul_of_nonneg_right hθ hr
  linarith only [h, hm, hre]

theorem small_dense_rate :
    ((11:ℚ)/10-5/12)*2 = 41/30 ∧ (41:ℚ)/30-4/3 = 1/30 ∧
      -2+8*(1/5)+(5:ℚ)/12 = 1/60 := by norm_num

theorem general_dense_scaling (κ : ℚ) :
    2*(1/2+3*κ)-2*(2-8*κ) = -3+22*κ ∧
      -2+8*κ+4*(1-(1/2+3*κ)+κ) = 0 ∧
      -2+8*κ+1-κ = -1+7*κ := by
  constructor
  · ring
  constructor <;> ring

theorem form_heat_cross (a b : ℚ) : 2*a*b ≤ a^2+b^2 := by
  nlinarith [sq_nonneg (a-b)]

#print axioms fractional_terms
#print axioms fractional_cross_terms
#print axioms relative_absorption
#print axioms renormalized_energy
#print axioms small_dense_rate
#print axioms general_dense_scaling
#print axioms form_heat_cross

end D06RelativeDenseHeat157
