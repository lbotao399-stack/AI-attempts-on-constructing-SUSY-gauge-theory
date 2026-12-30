import OriginalActualFrameRowMinimizer851
import OriginalActualRepairReferenceMeasurable851
import Mathlib.Tactic

/-! Actual finite compact SU2 global minimizer of the protected
pair objective. Common left rotation conjugates every true pair
word, so root fixing is exact without restricting the original
minimum. No arbitrary assumed minimizer. -/
namespace XuGap.ActualFrameRowMinimizer851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
 ActualRepairPathCompatibility851 ActualRepairReferenceMeasurable851
open scoped BigOperators
noncomputable section
variable {I J:Type}[Fintype I][Fintype J]

omit [Fintype I] in theorem actualPairCostContinuous (W:I→I→J→SU2)(w:J→ℝ)(i j:I):
    Continuous (fun h:I→SU2=>pairCost W w h i j):=by
  unfold pairCost
  apply continuous_finsetSum
  intro o _
  apply continuous_const.mul
  apply Continuous.pow
  apply chordContinuous.comp
  exact ((continuous_apply i).mul continuous_const).mul (continuous_apply j).inv

theorem actualTotalContinuous (W:I→I→J→SU2)(w:J→ℝ):
    Continuous (totalCost W w):=by
  unfold totalCost
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact actualPairCostContinuous W w i j

theorem actualGlobalMinimumExists (W:I→I→J→SU2)(w:J→ℝ):
    ∃h:I→SU2,∀g:I→SU2,totalCost W w h≤totalCost W w g:=by
  obtain ⟨h,_,hh⟩:=(isCompact_univ:IsCompact (Set.univ:Set (I→SU2))).exists_isMinOn
    Set.univ_nonempty (actualTotalContinuous W w).continuousOn
  exact ⟨h,fun g=>hh (Set.mem_univ g)⟩

theorem actualCommonLeftInvariant (W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2)(g:SU2):
    totalCost W w (fun i=>g*h i)=totalCost W w h:=by
  unfold totalCost pairCost
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro o _
  have he:g*h i*W i j o*(g*h j)⁻¹=g*(h i*W i j o*(h j)⁻¹)*g⁻¹:=by group
  rw [he,chordConj]

theorem actualRootedMinimumExists (W:I→I→J→SU2)(w:J→ℝ)(root:I):
    ∃h:I→SU2,h root=1 ∧ ∀g:I→SU2,totalCost W w h≤totalCost W w g:=by
  obtain ⟨h,hmin⟩:=actualGlobalMinimumExists W w
  refine ⟨fun i=>(h root)⁻¹*h i,by simp,?_⟩
  intro g
  rw [actualCommonLeftInvariant W w h (h root)⁻¹]
  exact hmin g

end
end XuGap.ActualFrameRowMinimizer851
#print axioms XuGap.ActualFrameRowMinimizer851.actualPairCostContinuous
#print axioms XuGap.ActualFrameRowMinimizer851.actualGlobalMinimumExists
#print axioms XuGap.ActualFrameRowMinimizer851.actualRootedMinimumExists
