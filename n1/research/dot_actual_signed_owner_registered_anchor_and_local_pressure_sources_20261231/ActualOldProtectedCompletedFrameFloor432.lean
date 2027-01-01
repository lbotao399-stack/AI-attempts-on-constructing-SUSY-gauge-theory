import OriginalActualFramePhysicalInverseAtMin851

/-! Actual protected mean-zero Hessian floor for EVERY
chart point in the literal weak box, not merely the
value of Hessian at one selected minimizer. -/
namespace XuGap.ActualFramePhysicalPair851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
  ActualFrameSqrtChart851 ActualFrameHessianPrice851
  ActualFrameRowMinimizer851 ActualRowColQuadratic851 Matrix
open scoped BigOperators
noncomputable section
variable {I J:Type*}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

theorem actualOldProtectedCompletedFrameFloor432
    (W:I→I→J→SU2)(w:J→ℝ)(z:I→ZVec)(δ:ℝ)
    (hδ:0≤δ)(hsmall:69120*δ<1)
    (hW:∀x y o,chord (W x y o)≤δ)(hz:∀i k,|z i k|≤18*δ)
    (hw:∀o,0≤w o)(hsw:∑o,w o=1):
    (completedPhysicalFrame W w z-
      (2-138240*δ)•(1:Matrix (Slot I) (Slot I) ℝ)).PosSemidef:=by
  unfold completedPhysicalFrame
  rw [actualProjectedFrameCompletion W w z hsw]
  have h:=actualFrameHessianFloor (physicalAveragePairErr W w z)
    (960*(18*δ)) (by positivity)
    (physicalAverageErrRow W w z (18*δ) (by positivity) (by linarith)
      (fun x y o=>(hW x y o).trans (by linarith)) hz hw hsw)
    (physicalAverageErrSupport W w z) (physicalAverageErrSymm W w z)
  have he:8*(960*(18*δ))=138240*δ:=by ring
  rwa [he] at h

end
end XuGap.ActualFramePhysicalPair851
