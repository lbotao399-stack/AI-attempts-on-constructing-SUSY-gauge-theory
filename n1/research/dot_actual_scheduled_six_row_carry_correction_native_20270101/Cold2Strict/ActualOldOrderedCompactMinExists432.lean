import ActualOldCompactFrameCostCore432
import ActualFramePairChordSquare432
import Mathlib.Topology.Order.Compact

/-! Existence of the literal original compact frame minimizer,
finite actual SU2 product, true complete pair objective. This
does not assert uniqueness, small log, or selected-chart
population. -/
namespace XuGap.ActualFrameRowMinimizer851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open scoped BigOperators
noncomputable section
variable {I J:Type}[Fintype I][DecidableEq I][Fintype J]

theorem actualOldCompactFundamentalContinuous432:
    Continuous (fundamental:SU2→Mat2):=by
  unfold fundamental ActualSU2HaarU01.mat
  exact continuous_subtype_val.comp continuous_subtype_val

theorem actualOldCompactChordContinuous432:Continuous (chord:SU2→ℝ):=by
  unfold chord traceReal Matrix.trace
  apply Real.continuous_sqrt.comp
  apply continuous_const.sub
  apply Complex.continuous_re.comp
  apply continuous_finset_sum
  intro i _
  exact (continuous_apply i).comp ((continuous_apply i).comp actualOldCompactFundamentalContinuous432)

theorem actualOldCompactSelectedPairContinuous432 (W:I→I→J→SU2)(w:J→ℝ)(i j:I):
    Continuous (fun h:I→SU2=>pairCost W w h i j):=by
  unfold pairCost
  apply continuous_finset_sum
  intro o _
  apply continuous_const.mul
  apply Continuous.pow _ 2
  apply actualOldCompactChordContinuous432.comp
  exact ((continuous_apply i).mul continuous_const).mul ((continuous_apply j).inv)

theorem actualOldCompactSelectedTotalContinuous432 (W:I→I→J→SU2)(w:J→ℝ):
    Continuous (fun h:I→SU2=>totalCost W w h):=by
  unfold totalCost
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  exact actualOldCompactSelectedPairContinuous432 W w i j

theorem actualOldCompactFrameMinExists432(W:I→I→J→SU2)(w:J→ℝ):
    ∃h:I→SU2,∀f,totalCost W w h≤totalCost W w f:=by
  obtain ⟨h,_,hh⟩:=
    isCompact_univ.exists_isMinOn (Set.univ_nonempty : (Set.univ:Set (I→SU2)).Nonempty)
      (actualOldCompactSelectedTotalContinuous432 W w).continuousOn
  exact ⟨h,fun f=>hh (Set.mem_univ f)⟩
end
end XuGap.ActualFrameRowMinimizer851
#print axioms XuGap.ActualFrameRowMinimizer851.actualOldCompactFrameMinExists432
