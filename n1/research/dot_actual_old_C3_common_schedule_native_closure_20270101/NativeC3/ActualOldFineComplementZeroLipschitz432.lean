import ActualHistoryUniformBoxCauchyShrink432
noncomputable section
namespace Step17Source.Occupied.HardTwo
theorem actualOldFineComplementZeroLipschitz432
    (f:HistMomentum→ℂ)(w M:ℝ)(hw:0<w)(hM:0≤M)
    (hA:∀p∈actualHistoryComplexBox432 w,AnalyticAt ℂ f p)
    (hB:∀p∈actualHistoryComplexBox432 w,‖f p‖≤M)
    (h0:f 0=0)(p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (w/2)):
    ‖f p‖≤(8*M/w)*‖p‖:=by
  have hz:(0:HistMomentum)∈actualHistoryComplexBox432 (w/2):=by
    intro i
    simp [hw]; positivity
  have hd:∀x∈actualHistoryComplexBox432 (w/2),DifferentiableAt ℂ f x:=by
    intro x hx
    exact (hA x (actualHistorySmallBallInside432 w hw x hx
      (Metric.mem_ball_self (by positivity)))).differentiableAt
  have hder:∀x∈actualHistoryComplexBox432 (w/2),‖fderiv ℂ f x‖≤8*M/w:=
    fun x hx=>actualHistoryUniformFDerivBound432 f w M hw hM hA hB x hx
  simpa [h0] using
    (actualHistoryComplexBoxConvex432 (w/2)).norm_image_sub_le_of_norm_fderiv_le hd hder hz hp
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementZeroLipschitz432
