import ActualCompatibleSmoothClip432
import ActualClipAsinScalarFTC432

/-! Discharge exactly the named scalar hasin input of the actual
compatible clipping source, with no held Gaussian or row imports.
Candidate source; replay pending. -/

noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualRepairCompactAngle851 XuGap.ActualRepairClippedField851
 XuGap.ActualNativeCurvatureChord851
open scoped Matrix

theorem actualClipAsinFactor_eq_scalar (s : ℝ) :
    actualClipAsinFactor s = ScalarFTC.actualClipAsinFactorScalar s := rfl

/-- The literal scalar equality that actualSmoothClipMatrix_eq requests.
The positivity assumption is its actual chord assumption, not an
independently supplied angle or clipped matrix identity. -/
theorem actualClipAsinFactor_angle (u : SU2) (h : 0 < chord u)
    (hx : (1/2:ℝ) < (fundamental u 0 0).re) :
    actualClipAsinFactor (actualClipNormSq u) =
      angle u / Real.sin (angle u) := by
  have hn : 0 ≤ chord u := Real.sqrt_nonneg _
  have hsq := chord_sq u
  have hch : chord u < 2 := by
    by_contra! hh
    have hprod : 0 ≤ (chord u-2)*(chord u+2) := by
      exact mul_nonneg (sub_nonneg.mpr hh) (by linarith)
    nlinarith
  have h0 : 0 < angle u := anglePositive u h
  have hpi : angle u < Real.pi := angleLtPi u hch
  have hcap : angle u < Real.pi/2 := by
    by_contra! hh
    have hc := Real.cos_nonpos_of_pi_div_two_le_of_le hh
      (show angle u ≤ Real.pi+Real.pi/2 by linarith [Real.pi_pos])
    rw [nativeAngleCos u] at hc
    linarith
  have hnorm : actualClipNormSq u = Real.sin (angle u)^2 := by
    rw [actualClipNormSq_value,←nativeAngleCos u]
    nlinarith [Real.sin_sq_add_cos_sq (angle u)]
  rw [hnorm,actualClipAsinFactor_eq_scalar]
  exact ScalarFTC.actualClipAsinFactorScalar_sin_sq (angle u) h0 hcap

/-- Actual existing physical clip with the named scalar hasin premise
removed. The other entire scalar-series premises are unchanged here;
their separate native source is ActualFrameExpScalarAndChord432. -/
theorem actualSmoothClipMatrix_eq_asin_bound (u : SU2) (d0 : ℝ) (hd : 0<d0)
    (hsmall : 2*d0<1) (χ : ℝ→ℝ) (hχ : ∀s,4≤s→χ s=0)
    (hcos : ∀r:ℝ,actualFrameCosSeries (r^2)=Real.cos r)
    (hsinc : ∀r:ℝ,r≠0→actualFrameSincSeries (r^2)=Real.sin r/r)
    (hsinc0 : actualFrameSincSeries 0=1) :
    actualSmoothClipMatrix u d0 χ = fundamental (compactClip u d0 χ) :=
  actualSmoothClipMatrix_eq u d0 hd hsmall χ hχ hcos hsinc hsinc0
    actualClipAsinFactor_angle

end Step17Source.Occupied.HardTwo
