import ActualOldCompactFrameCostCore432

/-! Actual compact complete pair objective is invariant under
independent gauge value at each physical sampled site. Common
left frame factor cancels in rooted connector. No assumption
that J-fold protected members lie inside one parent cell. -/
namespace XuGap.ActualFrameRowMinimizer851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualRepairPathCompatibility851
open scoped BigOperators
noncomputable section
variable {I J:Type}[Fintype I][DecidableEq I][Fintype J]

def actualOldPairGauge432(g:I→SU2)(W:I→I→J→SU2):I→I→J→SU2:=
  fun i j o=>g i*W i j o*(g j)⁻¹

def actualOldFrameGauge432(g:I→SU2)(c:SU2)(h:I→SU2):I→SU2:=
  fun i=>c*h i*(g i)⁻¹

theorem actualOldPairCostGauge432(g:I→SU2)(c:SU2)(W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2)(i j:I):
    pairCost (actualOldPairGauge432 g W) w (actualOldFrameGauge432 g c h) i j=
      pairCost W w h i j:=by
  unfold pairCost
  apply Finset.sum_congr rfl
  intro o ho
  have he:(actualOldFrameGauge432 g c h i)*(actualOldPairGauge432 g W i j o)*
      (actualOldFrameGauge432 g c h j)⁻¹=
        c*(h i*W i j o*(h j)⁻¹)*c⁻¹:=by
    unfold actualOldFrameGauge432 actualOldPairGauge432
    group
  rw [he,chordConj]

theorem actualOldTotalCostGauge432(g:I→SU2)(c:SU2)(W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2):
    totalCost (actualOldPairGauge432 g W) w (actualOldFrameGauge432 g c h)=totalCost W w h:=by
  unfold totalCost
  simp_rw [actualOldPairCostGauge432]

theorem actualOldFrameGaugeInverse432(g:I→SU2)(c:SU2)(h:I→SU2):
    actualOldFrameGauge432 g c (fun i=>c⁻¹*h i*g i)=h:=by
  funext i
  unfold actualOldFrameGauge432
  group

theorem actualOldTotalCostGaugeMinimum432(g:I→SU2)(c:SU2)(W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2)
    (hm:∀f,totalCost W w h≤totalCost W w f):
    ∀f,totalCost (actualOldPairGauge432 g W) w (actualOldFrameGauge432 g c h)≤
      totalCost (actualOldPairGauge432 g W) w f:=by
  intro f
  rw [actualOldTotalCostGauge432,←actualOldFrameGaugeInverse432 g c f,actualOldTotalCostGauge432]
  exact hm _

theorem actualOldRootedFrameGauge432(g:I→SU2)(c:SU2)(h:I→SU2)(r s:I):
    (actualOldFrameGauge432 g c h r)⁻¹*actualOldFrameGauge432 g c h s=
      g r*((h r)⁻¹*h s)*(g s)⁻¹:=by
  unfold actualOldFrameGauge432
  group

end
end XuGap.ActualFrameRowMinimizer851
#print axioms XuGap.ActualFrameRowMinimizer851.actualOldTotalCostGaugeMinimum432
#print axioms XuGap.ActualFrameRowMinimizer851.actualOldRootedFrameGauge432
