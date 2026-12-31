import ActualClipAsinScalarDerivative432
import ActualClipAsinPhysicalRebind432
import ActualProtectedHeldRelativeLog432
import Mathlib.Analysis.Complex.RealDeriv

/-! Exact protected physical coordinate/Haar differentiability from
entrywise differentiable actual native group curves. No generic
independent log/Haar derivative assumption. Candidate, not replayed. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualRepairCompactAngle851 XuGap.ActualRepairClippedField851
 XuGap.ActualNativeCurvatureChord851
open Filter
open scoped Topology BigOperators Matrix

theorem actualProtectedAngleCap (u : SU2)
    (h : 0<chord u) (hx : (1/2:ℝ)<(fundamental u 0 0).re) :
    0<angle u ∧ angle u<Real.pi/2 := by
  have hn : 0≤chord u := Real.sqrt_nonneg _
  have hc := chord_sq u
  have hch : chord u<2 := by
    by_contra! hh
    have hp := mul_nonneg (sub_nonneg.mpr hh) (show 0≤chord u+2 by linarith)
    nlinarith
  have h0 := anglePositive u h
  have hpi := angleLtPi u hch
  refine ⟨h0,?_⟩
  by_contra! hh
  have hh' := Real.cos_nonpos_of_pi_div_two_le_of_le hh
    (show angle u≤Real.pi+Real.pi/2 by linarith [Real.pi_pos])
  rw [nativeAngleCos u] at hh'
  linarith

theorem actualClipAsinFactor_positive (u : SU2)
    (hx : (1/2:ℝ)<(fundamental u 0 0).re) :
    0<actualClipAsinFactor (actualClipNormSq u) := by
  by_cases hz : chord u=0
  · have hu := chordZero u hz
    subst u
    have hn : actualClipNormSq (1:SU2)=0 := by
      rw [actualClipNormSq_value]
      simp [show fundamental (1:SU2)=(1:Mat2) from rfl]
    rw [hn,actualClipAsinFactor_eq_scalar,ScalarFTC.actualClipAsinFactorScalar_zero]
    norm_num
  · have h : 0<chord u := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
    obtain ⟨h0,hcap⟩:=actualProtectedAngleCap u h hx
    rw [actualClipAsinFactor_angle u h hx]
    exact div_pos h0 (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]))

/-- Exact cancellation of apparent two scalar derivatives: physical
S(norm(log)^2) is 1/F(norm(qvec)^2), where S is the actual sinc
series and F the actual asin integral. Identity included. -/
theorem actualProtectedLogSinc_eq (u : SU2)
    (hx : (1/2:ℝ)<(fundamental u 0 0).re) :
    actualFrameSincSeries (∑c,(actualProtectedRelativeLog3 u c)^2) =
      (actualClipAsinFactor (actualClipNormSq u))⁻¹ := by
  by_cases hz : chord u=0
  · have hu := chordZero u hz
    subst u
    have hv : actualClipVector (1:SU2)=0 := by
      ext i
      fin_cases i <;> simp [actualClipVector,show fundamental (1:SU2)=(1:Mat2) from rfl]
    simp [actualProtectedRelativeLog3,actualClipNormSq,hv,
      actualClipAsinFactor_eq_scalar,ScalarFTC.actualClipAsinFactorScalar_zero,
      Fin.sum_univ_three,actualFrameSincZero]
  · have h : 0<chord u := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
    obtain ⟨h0,hcap⟩:=actualProtectedAngleCap u h hx
    have hsin : Real.sin (angle u)≠0 :=
      (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])).ne'
    have hnorm : actualClipNormSq u=Real.sin (angle u)^2 := by
      rw [actualClipNormSq_value,←nativeAngleCos u]
      nlinarith [Real.sin_sq_add_cos_sq (angle u)]
    have hlognorm :
        (∑c,(actualProtectedRelativeLog3 u c)^2)=(angle u)^2 := by
      have hsum : (∑c,(actualProtectedRelativeLog3 u c)^2)=
          (actualClipAsinFactor (actualClipNormSq u))^2 * actualClipNormSq u := by
        simp [actualProtectedRelativeLog3,actualClipNormSq,Fin.sum_univ_three]
        ring
      rw [hsum,actualClipAsinFactor_angle u h hx,hnorm]
      field_simp [hsin]
    rw [hlognorm,actualFrameSincSquareEval _ h0.ne',actualClipAsinFactor_angle u h hx]
    field_simp [hsin,h0.ne']

theorem actualClipVector_curve_differentiableAt (U : ℝ→SU2) (s : ℝ)
    (hU : ∀i j,DifferentiableAt ℝ (fun t=>fundamental (U t) i j) s)
    (c : Fin 3) :
    DifferentiableAt ℝ (fun t=>actualClipVector (U t) c) s := by
  fin_cases c
  · exact Complex.differentiable_im.differentiableAt.comp s (hU 0 0)
  · exact Complex.differentiable_re.differentiableAt.comp s (hU 0 1)
  · exact Complex.differentiable_im.differentiableAt.comp s (hU 0 1)

theorem actualClipAsinFactor_curve_differentiableAt (U : ℝ→SU2) (s : ℝ)
    (hU : ∀i j,DifferentiableAt ℝ (fun t=>fundamental (U t) i j) s)
    (hx : (1/2:ℝ)<(fundamental (U s) 0 0).re) :
    DifferentiableAt ℝ (fun t=>actualClipAsinFactor (actualClipNormSq (U t))) s := by
  have hnorm : actualClipNormSq (U s)<1 := by
    rw [actualClipNormSq_value]
    nlinarith [sq_pos_of_pos (show 0<(fundamental (U s) 0 0).re by linarith)]
  have hN : DifferentiableAt ℝ (fun t=>actualClipNormSq (U t)) s := by
    unfold actualClipNormSq
    exact DifferentiableAt.fun_sum (fun c _ =>
      (actualClipVector_curve_differentiableAt U s hU c).pow 2)
  have hD := (ScalarFTC.actualClipAsinFactorScalar_hasDerivAt _ hnorm).comp s hN.hasDerivAt
  rw [show (fun t => actualClipAsinFactor (actualClipNormSq (U t))) =
      (ScalarFTC.actualClipAsinFactorScalar ∘ fun t => actualClipNormSq (U t)) by
    funext t
    exact actualClipAsinFactor_eq_scalar _]
  exact hD.differentiableAt

theorem actualProtectedRelativeLog3_curve_differentiableAt (U : ℝ→SU2) (s : ℝ)
    (hU : ∀i j,DifferentiableAt ℝ (fun t=>fundamental (U t) i j) s)
    (hx : (1/2:ℝ)<(fundamental (U s) 0 0).re) (c : Fin 3) :
    DifferentiableAt ℝ (fun t=>actualProtectedRelativeLog3 (U t) c) s := by
  have hF := actualClipAsinFactor_curve_differentiableAt U s hU hx
  fin_cases c
  · exact hF.mul (actualClipVector_curve_differentiableAt U s hU 2)
  · exact hF.mul (actualClipVector_curve_differentiableAt U s hU 1)
  · exact hF.mul (actualClipVector_curve_differentiableAt U s hU 0)

/-- The original normalized Haar scalar evaluated at actual protected
log is differentiable through the same scalar integral F, including
the identity, without assuming a separate sinc-series derivative. -/
theorem actualProtectedHaarLog_curve_differentiableAt (U : ℝ→SU2) (s : ℝ)
    (hU : ∀i j,DifferentiableAt ℝ (fun t=>fundamental (U t) i j) s)
    (hx : (1/2:ℝ)<(fundamental (U s) 0 0).re) :
    DifferentiableAt ℝ (fun t=>(2*Real.pi^2)⁻¹*
      (actualFrameSincSeries (∑c,(actualProtectedRelativeLog3 (U t) c)^2))^2) s := by
  have hF := actualClipAsinFactor_curve_differentiableAt U s hU hx
  have hpos := actualClipAsinFactor_positive (U s) hx
  have hD := ((hF.inv hpos.ne').pow 2).const_mul ((2*Real.pi^2)⁻¹)
  have hc := (Complex.differentiable_re.differentiableAt.comp s (hU 0 0)).continuousAt
  have hev : ∀ᶠ t in 𝓝 s,(1/2:ℝ)<(fundamental (U t) 0 0).re :=
    hc.eventually (Ioi_mem_nhds hx)
  apply hD.congr_of_eventuallyEq
  filter_upwards [hev] with t ht
  rw [actualProtectedLogSinc_eq (U t) ht]
  rfl

/-- Matrix coordinates of actual held relative Ufixed*(Ubar)^-1.
Inverse is the actual compact adjoint, not arbitrary matrix inverse. -/
theorem actualHeldRelativeEntries_differentiableAt (Ufixed : SU2) (Ubar : ℝ→SU2)
    (s : ℝ) (hU : ∀i j,DifferentiableAt ℝ (fun t=>fundamental (Ubar t) i j) s)
    (i j : Fin 2) :
    DifferentiableAt ℝ (fun t=>fundamental (Ufixed*(Ubar t)⁻¹) i j) s := by
  simp only [fund_mul,fund_inv,Matrix.mul_apply,Matrix.star_apply]
  exact DifferentiableAt.fun_sum (fun k _ =>
    (Complex.differentiable_conj.differentiableAt.comp s (hU j k)).const_mul
      (fundamental Ufixed i k))

end Step17Source.Occupied.HardTwo
