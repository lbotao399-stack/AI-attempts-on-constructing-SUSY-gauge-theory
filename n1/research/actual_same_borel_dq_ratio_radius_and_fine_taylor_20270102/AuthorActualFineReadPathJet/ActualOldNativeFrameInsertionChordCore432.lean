import ActualOldNativeSinePathQuadraticCore432
import ActualOldCompactGivenMinSameRaw432
import OriginalActualNativeQuaternionChord851
import OriginalActualRepairPathCompatibility851
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualRepairCompactAngle851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
noncomputable section

/-- Actual compact SU2 physical exponential, all real color inputs.
Uniform chord estimate, with physical color sup norm, no finite-volume
factor or use of an arbitrary local selector. -/
theorem actualOldNativeFrameInsertionChord432(v:Fin 3→ℝ):
    chord (actualFrameExpGroup v)≤2*‖v‖:=by
  let a:=Real.sqrt (∑c:Fin 3,v c^2)
  have ha:0≤a:=Real.sqrt_nonneg _
  have ha2:a^2=∑c:Fin 3,v c^2:=Real.sq_sqrt (by positivity)
  have hsq:=chord_sq (actualFrameExpGroup v)
  rw [actualFrameExpGroupMatrix,actualFrameExpQuat,←ha2,actualFrameCosSquareEval] at hsq
  have hv:∀c:Fin 3,(v c)^2≤‖v‖^2:=by
    intro c
    have h:= (sq_le_sq₀ (abs_nonneg (v c)) (norm_nonneg v)).2
      (show |v c|≤‖v‖ from by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v c)
    simpa only [sq_abs] using h
  have hsum:∑c:Fin 3,v c^2≤3*‖v‖^2:=by
    calc
      _≤∑_:Fin 3,‖v‖^2:=Finset.sum_le_sum (fun c _=>hv c)
      _=3*‖v‖^2:=by simp
  have hcos:chord (actualFrameExpGroup v)^2=2-2*Real.cos a:=by
    simpa [quat,Complex.add_re,Complex.mul_re,←Complex.ofReal_cos] using hsq
  have hs:4*(Real.sin (a/2))^2≤a^2:=by
    have hh:=Real.abs_sin_le_abs (x:=a/2)
    have hb:|a/2|=a/2:=abs_of_nonneg (by positivity)
    rw [hb] at hh
    have h2:= (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hh
    rw [sq_abs] at h2
    nlinarith
  have hdouble:=Real.cos_two_mul (a/2)
  rw [show 2*(a/2)=a by ring] at hdouble
  have hc:chord (actualFrameExpGroup v)^2≤4*‖v‖^2:=by
    nlinarith [hcos,hdouble,Real.sin_sq_add_cos_sq (a/2),hs,ha2,hsum,sq_nonneg ‖v‖]
  have hc0:0≤chord (actualFrameExpGroup v):=Real.sqrt_nonneg _
  exact (sq_le_sq₀ hc0 (by positivity:0≤2*‖v‖)).1 (by nlinarith only [hc])

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFrameInsertionChord432
