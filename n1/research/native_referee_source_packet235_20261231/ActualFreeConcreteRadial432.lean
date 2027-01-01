import ActualFreeRadialResidues432
import ActualRadialCutoffLite432
import ActualRadialAngularLite432
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The actual shrinking local plateau used in the free flux
proof. Explicit smooth transition composition, not an unspecified
bump function base. Its directional derivative pays literal radial
weight and angular moments. -/
namespace ChargeCalibration
open GoT LatticeGap MeasureTheory Set Metric ActualRadialIntegralLite432
open scoped BigOperators ContDiff
noncomputable section

def radialCutoffFun (x : E4) (r : ℝ) (z : E4) : ℂ :=
  (fluxChi (‖z-x‖/r):ℂ)

theorem radialCutoff_smooth (x : E4) (r : ℝ) (hr : 0<r) :
    ContDiff ℝ ∞ (radialCutoffFun x r) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : z=x
  · subst z
    have ht : Continuous (fun z:E4=>‖z-x‖/r) := by fun_prop
    have he : ∀ᶠ z in 𝓝 x,‖z-x‖/r<1 :=
      ht.continuousAt (lt_mem_nhds (by simp))
    apply (contDiffAt_const (c:=(1:ℂ))).congr_of_eventuallyEq
    exact he.mono fun z hz=>by simp [radialCutoffFun,fluxChi_one hz.le]
  · unfold radialCutoffFun
    exact Complex.ofRealCLM.contDiffAt.comp (x:=z)
      (fluxChi_smooth.contDiffAt.comp z
        (((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr h)).div_const r))

theorem radialCutoff_support (x : E4) (r : ℝ) (hr : 0<r) :
    tsupport (radialCutoffFun x r)⊆closedBall x (2*r) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra h
  have hd : 2≤‖z-x‖/r := by
    rw [mem_closedBall,dist_eq_norm] at h
    exact (le_div_iff₀ hr).2 (le_of_not_ge h)
  apply hz
  simp [radialCutoffFun,fluxChi_zero hd]

def actualRadialCutoff (x : E4) (r : ℝ) (hr : 0<r) : Test :=
  (isCompact_closedBall.of_isClosed_subset isClosed_tsupport (radialCutoff_support x r hr)).toSchwartzMap
    (radialCutoff_smooth x r hr)

theorem actualRadialCutoff_apply (x : E4) (r : ℝ) (hr : 0<r) (z : E4) :
    actualRadialCutoff x r hr z=radialCutoffFun x r z := rfl

theorem actualRadialCutoff_plateau (x : E4) (r : ℝ) (hr : 0<r) {z : E4}
    (h : z∈ball x r) : actualRadialCutoff x r hr z=1 := by
  rw [actualRadialCutoff_apply,radialCutoffFun]
  have hh : ‖z-x‖/r≤1 := by
    rw [div_le_iff₀ hr,one_mul]
    simpa [mem_ball,dist_eq_norm] using (show dist z x<r from h).le
  rw [fluxChi_one hh,Complex.ofReal_one]

/-- Physical gradient along a literal Euclidean coordinate.
The sign is outward radial, while fluxChi' integrates to −1. -/
theorem norm_axis_derivative (z : E4) (hz : z≠0) (i : Fin 4) :
    fderiv ℝ (fun z:E4=>‖z‖) z (EuclideanSpace.single i 1)=z i/‖z‖ := by
  have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  have hf : (fun t:E4=>Real.sqrt (‖t‖^2))=(fun t=>‖t‖) := by
    funext t
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hf] at h
  rw [h.fderiv]
  simp [ContinuousLinearMap.smul_apply,innerSL_apply_apply,EuclideanSpace.inner_single_right,
    Real.sqrt_sq,abs_of_nonneg (norm_nonneg z)]
  field_simp [norm_ne_zero_iff.mpr hz]

theorem radialCutoff_derivative (x z : E4) (r : ℝ) (hr : 0<r) (hz : z≠x) (μ : Fin 4) :
    profile [μ] (actualRadialCutoff x r hr) z =
      ((deriv fluxChi (‖z-x‖/r)/r *
        ((z-x) (μ+1)/‖z-x‖):ℝ):ℂ) := by
  rw [ordinary_profile_apply]
  change fderiv ℝ (radialCutoffFun x r) z _=_
  unfold radialCutoffFun
  have hn : DifferentiableAt ℝ (fun t:E4=>‖t‖) (z-x) :=
    (contDiffAt_id.norm ℝ (sub_ne_zero.mpr hz)).differentiableAt (by simp)
  have hnorm : DifferentiableAt ℝ (fun t:E4=>‖t-x‖) z :=
    differentiableAt_comp_sub _ |>.mpr hn
  have hchi := (fluxChi_smooth.differentiable (by simp) (‖z-x‖/r)).hasDerivAt
  have hscale := hnorm.hasFDerivAt.div_const r
  have h := (Complex.ofRealCLM.hasFDerivAt.comp z (hchi.hasFDerivAt.comp z hscale))
  rw [h.fderiv]
  simp [ContinuousLinearMap.comp_apply,fderiv_comp_sub,norm_axis_derivative _ (sub_ne_zero.mpr hz)]
  push_cast
  ring

end
end ChargeCalibration

#print axioms ChargeCalibration.radialCutoff_smooth
#print axioms ChargeCalibration.actualRadialCutoff_plateau
#print axioms ChargeCalibration.radialCutoff_derivative
