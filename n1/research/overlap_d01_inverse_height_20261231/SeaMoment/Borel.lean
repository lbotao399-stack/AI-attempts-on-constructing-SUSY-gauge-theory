import SeaMoment.Tests

/-! Use one real test in both the original link integral and the positive height measure. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMoment

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
variable (r : FixedRegulator) {x y e A : ℝ} {v : ℝ → ℝ}
  (hv : Measurable v) (lo : ∀ c, 0 ≤ v c) (hi : ∀ c, v c ≤ 1)

def weighted (r : FixedRegulator) (x : ℝ) (v : ℝ → ℝ) (U : r.gaugeConfig) :=
  density r x U * total U x v

theorem complex_bound (c : ℝ) (l : 0 ≤ v c) (h : v c ≤ 1) :
    ‖(v c : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real,Real.norm_of_nonneg l]

theorem weighted_eq (hx : 0 < x) (hu : x ≤ 1) (v : ℝ → ℝ) (U : r.gaugeConfig) :
    (gathered (tuned r x hx hu) (fun c => (v c:ℂ)) U).re = weighted r x v U := by
  rw [gathered,tuned_density,mass_eq,weighted,total]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Complex.re_sum]

include hv lo hi

theorem weighted_ok (hx : 0 < x) (hu : x ≤ 1) :
    Integrable (weighted r x v) (linkMeasure r.geometry.n) := by
  have f := (gathered_ok (tuned_rho r x hx hu) (Complex.continuous_ofReal.measurable.comp hv)
    (fun c => complex_bound c (lo c) (hi c))).re
  change Integrable (fun U => (gathered (tuned r x hx hu) (fun c => (v c:ℂ)) U).re)
    (linkMeasure r.geometry.n) at f
  simp only [weighted_eq] at f
  exact f

theorem average (hx : 0 < x) (hu : x ≤ 1) :
    (∫ U, weighted r x v U ∂linkMeasure r.geometry.n) =
      slots r * SeaZero.volume r x * ∫ c, v c ∂readings r x := by
  have hs := tuned_rho r x hx hu
  have m : Measurable (fun c => (v c:ℂ)) := Complex.continuous_ofReal.measurable.comp hv
  have b := fun c => complex_bound c (lo c) (hi c)
  have f := integrated_real hs m b
  rw [represent_common hs m b,integral_complex_ofReal,Complex.ofReal_re,
      SeaFilter.scale,tuned_volume] at f
  simp only [weighted_eq] at f
  rw [readings,dif_pos ⟨hx,hu⟩]
  exact f

theorem limit_zero :
    Tendsto (fun j => ∫ c, v c ∂readings r (grid j))
      atTop (𝓝 (∫ c, v c ∂readings r 0)) := by
  have m : Measurable (fun c => (v c:ℂ)) := Complex.continuous_ofReal.measurable.comp hv
  have h := integral_limit r m (fun c => complex_bound c (lo c) (hi c))
  simp only [integral_complex_ofReal] at h
  simp only [at_grid,at_zero]
  exact_mod_cast (Complex.continuous_re.tendsto _).comp h

#print axioms XuGap.SeaMoment.weighted
#print axioms XuGap.SeaMoment.complex_bound
#print axioms XuGap.SeaMoment.weighted_eq
#print axioms XuGap.SeaMoment.weighted_ok
#print axioms XuGap.SeaMoment.average
#print axioms XuGap.SeaMoment.limit_zero

end XuGap.SeaMoment
