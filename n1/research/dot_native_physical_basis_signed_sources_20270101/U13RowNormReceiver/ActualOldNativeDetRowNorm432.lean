import Mathlib.Analysis.Matrix.Normed
/-! Exact row absolute sum is the finite infinity operator norm
used by the determinant path Neumann expansion. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix Matrix.Norms.Operator BigOperators
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeDetRowNorm432 (E:Matrix I I ℝ)(δ:ℝ)(hδ:0≤δ)
    (hE:∀i:I,∑j:I,|E i j|≤δ): ‖E‖≤δ:=by
  rw [Matrix.linfty_opNorm_def,←Real.coe_toNNReal _ hδ]
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i hi
  apply NNReal.coe_le_coe.mp
  simpa [Real.coe_toNNReal _ hδ,NNReal.coe_sum,Real.norm_eq_abs] using hE i
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetRowNorm432
