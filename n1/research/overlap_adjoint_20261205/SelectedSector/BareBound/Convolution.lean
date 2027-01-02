import WeightedTree.Actual
import XuGap.ActualU1SignScalarU01

/-! Apply the pinned ActualU1SignScalarU01.c_conv to the original matrix terms. The convolution identity is algebraic and applied before any convergence argument. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} (H : Op n)
open Finset HasAntidiagonal

def terms (k : ℕ) := (signCoeff k : ℂ) • (slack H)^k

theorem diagonal (k : ℕ) :
    ∑ ij ∈ antidiagonal k, terms H ij.1 * terms H ij.2 = (slack H)^k := by
  calc
    _ = ∑ ij ∈ antidiagonal k, ((signCoeff ij.1*signCoeff ij.2:ℝ):ℂ) • (slack H)^k := by
      refine sum_congr rfl fun ij hij => ?_
      rw [terms,terms,smul_mul_assoc,mul_smul_comm,smul_smul,← pow_add,mem_antidiagonal.mp hij,
        Complex.ofReal_mul]
    _ = _ := by rw [← sum_smul,← Complex.ofReal_sum,ActualU1SignScalarU01.c_conv,Complex.ofReal_one,one_smul]

end
end XuGap.BareBound
#print axioms XuGap.BareBound.terms
#print axioms XuGap.BareBound.diagonal
