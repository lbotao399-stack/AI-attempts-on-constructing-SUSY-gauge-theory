import ActualProtectedHeldRelativeLog432
import Step05ReboundCompactLogCore432

/-! Bridge the exact actual protected asin-log to the already native
old compact angle-log on the genuine positive endpoint collar.
This supplies the right inverse, not only log(exp(a))=a.
Source-only until checked in the complete native project. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
open scoped Matrix BigOperators
noncomputable section

theorem actualCorrectedProtectedLog_eq_compactJan02(u:SU2)(hu:chord u<1):
    actualProtectedRelativeLog3 u=actualOldCompactLogVector432 u:=by
  have hn:0≤chord u:=Real.sqrt_nonneg _
  have hx:(1/2:ℝ)<(fundamental u 0 0).re:=by
    nlinarith [chord_sq u,mul_pos (sub_pos.mpr hu) (show 0<1+chord u by positivity)]
  by_cases h:0<chord u
  · unfold actualProtectedRelativeLog3 actualOldCompactLogVector432
    rw [actualClipAsinFactor_angle u h hx]
    funext c
    fin_cases c <;> simp [actualClipVector]
  · have hz:chord u=0:=le_antisymm (le_of_not_gt h) hn
    have hx1:(fundamental u 0 0).re=1:=by nlinarith [chord_sq u]
    have hp:=physicalUnitNorm u
    have h0:(fundamental u 0 0).im=0:=by nlinarith [sq_nonneg (fundamental u 0 1).re,sq_nonneg (fundamental u 0 1).im]
    have h1:(fundamental u 0 1).re=0:=by nlinarith [sq_nonneg (fundamental u 0 0).im,sq_nonneg (fundamental u 0 1).im]
    have h2:(fundamental u 0 1).im=0:=by nlinarith [sq_nonneg (fundamental u 0 0).im,sq_nonneg (fundamental u 0 1).re]
    funext c
    fin_cases c <;> simp [actualProtectedRelativeLog3,actualOldCompactLogVector432,actualClipVector,h0,h1,h2]

theorem actualCorrectedProtectedLogEndpointJan02(u:SU2)(hu:chord u<1):
    actualFrameExpGroup (actualProtectedRelativeLog3 u)=u:=by
  rw [actualCorrectedProtectedLog_eq_compactJan02 u hu]
  exact actualOldCompactLogExp432 u (by linarith)

theorem actualCorrectedProtectedLogRadiusJan02(u:SU2)(hu:chord u<1):
    Real.sqrt (∑c:Fin 3,(actualProtectedRelativeLog3 u c)^2)≤2*chord u:=by
  rw [actualCorrectedProtectedLog_eq_compactJan02 u hu,actualOldCompactLogVectorSq432 u (by linarith),
    Real.sqrt_sq_eq_abs,abs_of_nonneg (Real.arccos_nonneg _)]
  exact (actualOldCompactAngleLeChord432 u).trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (Real.sqrt_nonneg _))

end
end Step17Source.Occupied.HardTwo
