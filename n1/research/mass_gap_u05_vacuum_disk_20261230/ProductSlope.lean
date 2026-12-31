import SeaDisk.FactorLine
import SeaDisk.ProductRule
import BoundaryWords.SpectralShare

/-! Evaluate logarithmic derivatives without dividing by a density or choosing a branch. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory Polynomial
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {z : ℂ} {k d : ℕ} {A B : Op n}
open scoped ComplexOrder
variable {x : ℝ}

theorem quad_slope (p : 0 < m) (w : x ∈ Set.Icc (0:ℝ) 1) :
    (m:ℂ) * (derivative (massQuad x)).eval (m:ℂ) =
      2 * (BoundaryWords.occupied m x:ℂ) * (massQuad x).eval (m:ℂ) := by
  rw [quad_real,BoundaryWords.occupied,Complex.ofReal_div,mul_assoc,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (factor_strict p w).ne')]
  simp only [massQuad,map_add,derivative_C,derivative_mul,derivative_X_pow,
    zero_add,mul_zero,add_zero,eval_mul,eval_C,eval_pow,eval_X,
    Complex.ofReal_mul,Complex.ofReal_pow]
  norm_num
  ring

theorem product_slope {ι : Type} [DecidableEq ι] [Fintype ι] (F : ι → ℂ[X]) (J : ι → ℂ)
    (g : ∀ i, z * (derivative (F i)).eval z = 2 * J i * (F i).eval z) :
    z * (derivative (∏ i, F i)).eval z = 2 * (∑ i, J i) * (∏ i, F i).eval z := by
  rw [product_rule,eval_finset_sum,eval_prod,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,eval_prod,mul_left_comm,g i,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  ring

#print axioms SeaDisk.quad_slope
#print axioms SeaDisk.product_slope

end SeaDisk
end
