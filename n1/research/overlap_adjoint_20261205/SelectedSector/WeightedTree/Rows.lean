import WeightedTree.Word

/-! The same action on test rows intertwines the source and equation rows, at their literal powers of the spacing and for arbitrary mass. -/
namespace XuGap.WeightedTree
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge
open MeasureTheory
open scoped Matrix
variable {n : ℕ} [NeZero n] (g : Site n → SU2) (U : Config n) (β m : ℝ)

variable (a : ℝ) (f : Slot n → ℂ)

omit [NeZero n] in
theorem smear :
    smearedGluinoRow a (groupMatrix n 4 g *ᵥ f) = groupMatrix n 4 g *ᵥ smearedGluinoRow a f := by
  change ((a^2 * Real.sqrt a : ℝ):ℂ) • (groupMatrix n 4 g *ᵥ f) =
    groupMatrix n 4 g *ᵥ (((a^2 * Real.sqrt a : ℝ):ℂ) • f)
  rw [Matrix.mulVec_smul]

theorem row :
    equationRow a m U f = ((a * Real.sqrt a : ℝ):ℂ) • ((massive U m)ᵀ *ᵥ f) := by
  funext i
  simp only [equationRow,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem equation :
    equationRow a m (PatchGap.gauge g U) (groupMatrix n 4 g *ᵥ f) =
      groupMatrix n 4 g *ᵥ equationRow a m U f := by
  rw [row,row,massive_move,physicalGaugeConj_apply,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.mulVec_smul]
  have e : (groupMatrix n 4 g)ᵀ *ᵥ (groupMatrix n 4 g *ᵥ f) = f := by
    rw [Matrix.mulVec_mulVec,groupMatrix_orthogonal,Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,e]

end
end XuGap.WeightedTree
#print axioms XuGap.WeightedTree.smear
#print axioms XuGap.WeightedTree.row
#print axioms XuGap.WeightedTree.equation
