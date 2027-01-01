import ActualOldNativeDetRowNorm432
import ActualOldNativeInverseAndOwnWindowCapsUnified432
/-! A literal weighted row price bounds the actual unweighted
infinity operator norm (positive exponent since d≥0). -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowDecay851 XuGap.ActualPrincipalPathPower851
open scoped Matrix Matrix.Norms.Operator BigOperators
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeDetWeightedRowNorm432 (E:Matrix I I ℝ)(d:I→I→ℝ)(σ K:ℝ)
    (hσ:0≤σ)(hK:0≤K)(hd:∀i j,0≤d i j)
    (hE:∀i,∑j,weightAbs d σ E i j≤K): ‖E‖≤K:=by
  apply actualOldNativeDetRowNorm432 E K hK
  intro i
  calc
    _≤∑j,weightAbs d σ E i j:=by
      apply Finset.sum_le_sum
      intro j hj
      unfold weightAbs
      exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp_iff.mpr (mul_nonneg hσ (hd i j)))
    _≤K:=hE i
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWeightedRowNorm432
