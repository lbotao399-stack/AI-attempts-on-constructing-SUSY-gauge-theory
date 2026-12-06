import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open scoped BigOperators
namespace D06ScalarContact

theorem inverse_difference {R : Type*} [Ring R]
    (A B G H : R) (hAG : G*A=1) (hBH : B*H=1) :
    G-H=G*(B-A)*H := by
  calc
    G-H = G*(B*H)-(G*A)*H := by rw [hBH,hAG,mul_one,one_mul]
    _ = _ := by noncomm_ring

theorem diagonal_mix {R : Type*} [CommRing R] [Invertible (2:R)]
    (h₁ h₂ F₁₂ F₂₁ k a : R) :
    a*a*((h₁+h₂)*⅟(2:R)*k-(F₁₂+F₂₁)*⅟(2:R)*k)
    = a*a*⅟(2:R)*k*(h₁+h₂-F₁₂-F₂₁) := by ring

theorem paired_linear_cancel (D L R₁ R₂ : ℝ) :
    ((D+L+R₁)+(D-L+R₂))/2-D=(R₁+R₂)/2 := by ring

theorem normal_average (b : ℝ) (i j : Fin 4) :
    (∑ ν : Fin 4, if i=j ∧ i≠ν then b else 0)/4 =
      if i=j then 3*b/4 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ] <;> ring

theorem midpoint_const :
    (1/2:ℝ)*(1/12+1/12+2*(1/4)^2)=7/48 := by norm_num

theorem endpoint_const :
    (1/2:ℝ)*(1/3+1/3+2*(1/2)^2)=7/12 := by norm_num

theorem support_constants :
    (1/2:ℝ)*6*(7/12)*3=21/4 ∧
    (1/2:ℝ)*12*(7/48)*3=21/8 := by norm_num

theorem parity_holes_polynomial (w s : ℝ) (hs : s=1 ∨ s = -1) :
    (w-s)^6 = w^6-6*s*w^5+15*w^4-20*s*w^3+15*w^2-6*s*w+1 := by
  rcases hs with rfl|rfl <;> ring

theorem rectangle_marked_average (A B C S : ℝ)
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) (hS : 0≤S) :
    A*B+C*S ≤ (A+C)*(B+S) := by
  nlinarith [mul_nonneg hA hS,mul_nonneg hC hB]

#print axioms inverse_difference
#print axioms diagonal_mix
#print axioms paired_linear_cancel
#print axioms normal_average
#print axioms midpoint_const
#print axioms endpoint_const
#print axioms support_constants
#print axioms parity_holes_polynomial
#print axioms rectangle_marked_average
end D06ScalarContact
