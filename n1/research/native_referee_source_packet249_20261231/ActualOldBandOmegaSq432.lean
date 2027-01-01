import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fin.Tuple.Basic
noncomputable section
open scoped BigOperators
namespace ActualOldBand
open Complex
def d (q : Fin 4 → ℂ) (i : Fin 4) : ℂ := 1 - Complex.cos (q i)
def k (q : Fin 4 → ℂ) : ℂ := -1 + ∑ i,d q i
def omegaSq (q : Fin 4 → ℂ) : ℂ := (k q)^2 + ∑ i,(Complex.sin (q i))^2
theorem omegaSq_pair (q : Fin 4 → ℂ) :
    omegaSq q = 1 + 2*(d q 0*d q 1 + d q 0*d q 2 + d q 0*d q 3 +
      d q 1*d q 2 + d q 1*d q 3 + d q 2*d q 3) := by
  simp only [omegaSq,k,d,Fin.sum_univ_four]
  linear_combination Complex.sin_sq_add_cos_sq (q 0) +
    Complex.sin_sq_add_cos_sq (q 1) + Complex.sin_sq_add_cos_sq (q 2) +
    Complex.sin_sq_add_cos_sq (q 3)
end ActualOldBand
#print axioms ActualOldBand.omegaSq_pair
