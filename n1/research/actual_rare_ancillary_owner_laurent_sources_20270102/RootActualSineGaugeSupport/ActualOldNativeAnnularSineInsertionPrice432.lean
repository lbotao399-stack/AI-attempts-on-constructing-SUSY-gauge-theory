import ActualOldNativeFrameInsertionChordCore432
import ActualOldNativeSinePathQuadraticCore432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualRepairCompactAngle851
open scoped BigOperators Matrix
noncomputable section
/-- Literal compact exponential color is sinc times input, with
an actual quadratic weak bound for the difference from the same
physical tangent. No arbitrary local chart or fitted predictor. -/
theorem actualOldNativeAnnularSineExpPrice432(v:Fin 3→ℝ)(hv:‖v‖≤1)(c:Fin 3):
    |curvature (actualFrameExpGroup v) c-v c|≤‖v‖^2:=by
  let a:=Real.sqrt (∑d:Fin 3,v d^2)
  have ha:0≤a:=Real.sqrt_nonneg _
  have ha2:a^2=∑d:Fin 3,v d^2:=Real.sq_sqrt (by positivity)
  have hsum:∑d:Fin 3,v d^2≤3*‖v‖^2:=by
    calc
      _≤∑_:Fin 3,‖v‖^2:=Finset.sum_le_sum (fun d _=>by
        have h:= (sq_le_sq₀ (abs_nonneg (v d)) (norm_nonneg v)).2
          (show |v d|≤‖v‖ from by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v d)
        simpa [sq_abs] using h)
      _=_:=by simp
  have he:curvature (actualFrameExpGroup v) c=actualFrameSincSeries (a^2)*v c:=by
    unfold curvature
    rw [actualFrameExpGroupMatrix,actualFrameExpQuat,ha2]
    rcases colorCoeff_formula (quat (actualFrameCosSeries (∑d:Fin 3,v d^2))
      (actualFrameSincSeries (∑d:Fin 3,v d^2)*v 2)
      (actualFrameSincSeries (∑d:Fin 3,v d^2)*v 1)
      (actualFrameSincSeries (∑d:Fin 3,v d^2)*v 0)) with ⟨h0,h1,h2⟩
    fin_cases c
    · change colorCoeff (quat (actualFrameCosSeries (∑d:Fin 3,v d^2)) (actualFrameSincSeries (∑d:Fin 3,v d^2)*v 2) (actualFrameSincSeries (∑d:Fin 3,v d^2)*v 1) (actualFrameSincSeries (∑d:Fin 3,v d^2)*v 0)) 0 = actualFrameSincSeries (∑d:Fin 3,v d^2)*v 0
      rw [h0]
      simp [quat]
    · change colorCoeff (quat (actualFrameCosSeries (∑d:Fin 3,v d^2)) (actualFrameSincSeries (∑d:Fin 3,v d^2)*v 2) (actualFrameSincSeries (∑d:Fin 3,v d^2)*v 1) (actualFrameSincSeries (∑d:Fin 3,v d^2)*v 0)) 1 = actualFrameSincSeries (∑d:Fin 3,v d^2)*v 1
      rw [h1]
      simp [quat]
    · change colorCoeff (quat (actualFrameCosSeries (∑d:Fin 3,v d^2)) (actualFrameSincSeries (∑d:Fin 3,v d^2)*v 2) (actualFrameSincSeries (∑d:Fin 3,v d^2)*v 1) (actualFrameSincSeries (∑d:Fin 3,v d^2)*v 0)) 2 = actualFrameSincSeries (∑d:Fin 3,v d^2)*v 2
      rw [h2]
      simp [quat]
  rw [he,show actualFrameSincSeries (a^2)*v c-v c=(actualFrameSincSeries (a^2)-1)*v c by ring,abs_mul]
  have hS:|actualFrameSincSeries (a^2)-1|≤a^2/6:=by
    by_cases h:a=0
    · simp [h,actualFrameSincZero]
    · have hapos:0<a:=lt_of_le_of_ne ha (Ne.symm h)
      rw [actualFrameSincSquareEval a h,show Real.sin a/a-1=(Real.sin a-a)/a by field_simp,abs_div,abs_of_nonneg ha]
      apply (div_le_iff₀ hapos).2
      have hh:=Real.abs_sub_sin_le a
      rw [abs_of_nonneg ha,abs_sub_comm] at hh
      calc
        |Real.sin a-a| ≤ a^3/6 := hh
        _ = a^2/6*a := by ring
  have hc0:|v c|≤‖v‖:=by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v c
  have hc:|v c|≤1:=hc0.trans hv
  refine (mul_le_mul hS hc (abs_nonneg _) (by positivity)).trans ?_
  rw [ha2]
  nlinarith only [hsum,sq_nonneg (‖v‖)]
/-- True local insertion and original physical sine cochain:
the full change is the rotated physical tangent, with only the
quadratic exp error and the actual base chord correction. -/
theorem actualOldNativeAnnularSineInsertionPrice432(U:SU2)(v:Fin 3→ℝ)(hv:‖v‖≤1)
    (δ:ℝ)(hδ:0≤δ)(hU:chord U≤δ)(c:Fin 3):
    |curvature (actualFrameExpGroup v*U) c-curvature U c-v c|≤‖v‖^2+2*‖v‖*δ:=by
  have h1:=actualOldSineProductQuadratic432 (actualFrameExpGroup v) U c
  have h2:=actualOldNativeAnnularSineExpPrice432 v hv c
  have h3:chord (actualFrameExpGroup v)*chord U≤2*‖v‖*δ:=
    mul_le_mul (actualOldNativeFrameInsertionChord432 v) hU (Real.sqrt_nonneg _) (by positivity)
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularSineExpPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularSineInsertionPrice432
