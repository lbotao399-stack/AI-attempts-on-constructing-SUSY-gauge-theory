import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Overlap.Separated
set_option maxHeartbeats 1000000

open Matrix
open scoped ComplexConjugate

def pairBlock (z w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![z, w; -conj w, conj z]

theorem pair_det (z w : ℂ) : (pairBlock z w).det = ((‖z‖^2 + ‖w‖^2 : ℝ) : ℂ) := by
  rw [pairBlock, det_fin_two_of, mul_neg, sub_neg_eq_add, Complex.mul_conj', Complex.mul_conj']
  push_cast
  rfl

theorem pair_price (z w : ℂ) : ‖(pairBlock z w).det‖ = ‖z‖^2 + ‖w‖^2 := by
  rw [pair_det, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  positivity

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Pair replacement in the last two rows, after paired row permutation.
The other rows are unchanged in coordinates of the original square matrix. -/
theorem replaced_price (G : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℂ)
    (T : Matrix (Fin 2) ι ℂ) (z w : ℂ) :
    ‖(fromBlocks 1 0 T (pairBlock z w) * G).det‖ = ‖G.det‖ * (‖z‖^2 + ‖w‖^2) := by
  rw [det_mul, det_fromBlocks_zero₁₂, det_one, one_mul, norm_mul, pair_price, mul_comm]

/-- Appending one complete line on each sign controls both residual coordinates. -/
theorem appended_price (G : Matrix ι ι ℂ) [Invertible G]
    (B : Matrix ι (Fin 2) ℂ) (A : Matrix (Fin 2) ι ℂ)
    (D : Matrix (Fin 2) (Fin 2) ℂ) (z w : ℂ)
    (hs : D - A * ⅟ G * B = pairBlock z w) :
    ‖(fromBlocks G B A D).det‖ = ‖G.det‖ * (‖z‖^2 + ‖w‖^2) := by
  rw [det_fromBlocks₁₁, hs, norm_mul, pair_price]

/-- The same compulsory-row price multiplies the two sides. -/
theorem paired_sum {ν : Type} (s : Finset ν) (d : ℝ) (G : Matrix ι ι ℂ) [Invertible G]
    (B : ν → Matrix ι (Fin 2) ℂ) (A : Matrix (Fin 2) ι ℂ)
    (D : ν → Matrix (Fin 2) (Fin 2) ℂ) (z w : ν → ℂ)
    (hs : ∀ i ∈ s, D i - A * ⅟ G * B i = pairBlock (z i) (w i)) :
    (∑ i ∈ s, d * ‖(fromBlocks G (B i) A (D i)).det‖) =
    d * ‖G.det‖ * ∑ i ∈ s, (‖z i‖^2 + ‖w i‖^2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [appended_price G _ _ _ _ _ (hs i hi), mul_assoc]

#print axioms Overlap.Separated.pairBlock
#print axioms Overlap.Separated.pair_det
#print axioms Overlap.Separated.pair_price
#print axioms Overlap.Separated.replaced_price
#print axioms Overlap.Separated.appended_price
#print axioms Overlap.Separated.paired_sum

end Overlap.Separated
