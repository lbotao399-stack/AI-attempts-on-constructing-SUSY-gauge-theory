import XuGap.OriginalMarkedGaussianDiagonal944
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The physical real comparison Gaussian covariance is whitened
and its simultaneous tilt diagonalized by ONE actual invertible
linear change. This theorem removes the common Jacobian exactly;
the original covariance and its algebraic spectral identity
are explicit inputs, not independent coordinates postulated. -/
namespace XuGap
open MeasureTheory Matrix
open scoped BigOperators ENNReal
set_option maxHeartbeats 1000000

theorem originalCommonGaussianChange944 {ι:Type} [Fintype ι] [DecidableEq ι]
    (M:Matrix ι ι ℝ) (hM:M.det≠0) (f: (ι→ℝ)→ℝ) (hf:StronglyMeasurable f) :
    (∫ z:ι→ℝ,f (M.toLin' z)) = |M.det⁻¹| *(∫ z:ι→ℝ,f z) := by
  have hm:Measurable M.toLin':= M.toLin'.continuous_of_finiteDimensional.measurable
  rw [←integral_map_of_stronglyMeasurable hm hf, Real.map_matrix_volume_pi_eq_smul_volume_pi hM,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

theorem originalCommonGaussianRatio944 {ι:Type} [Fintype ι] [DecidableEq ι]
    (M:Matrix ι ι ℝ) (hM:M.det≠0)
    (f g:(ι→ℝ)→ℝ) (hf:StronglyMeasurable f) (hg:StronglyMeasurable g) :
    (∫ z:ι→ℝ,f (M.toLin' z))/(∫ z:ι→ℝ,g (M.toLin' z))=
    (∫ z:ι→ℝ,f z)/(∫ z:ι→ℝ,g z) := by
  rw [originalCommonGaussianChange944 M hM f hf,originalCommonGaussianChange944 M hM g hg]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr (inv_ne_zero hM))

/-- Actual simultaneous quadratic normal forms give the exact
Gaussian ratio and the common covariance tilt bound. -/
theorem originalPhysicalGaussianTilt944 {ι:Type} [Fintype ι] [DecidableEq ι]
    (M:Matrix ι ι ℝ) (hM:M.det≠0)
    (q r:(ι→ℝ)→ℝ) (hq:Measurable q) (hr:Measurable r) (u:ι→ℝ)
    (qform:∀ z, q (M.toLin' z)=∑ i,(z i)^2)
    (rform:∀ z, r (M.toLin' z)=∑ i,(1-u i)*(z i)^2)
    (hu:∀ i,0≤u i) (hu1:∀ i,u i≤1/2) {R:ℝ} (htrace:∑ i,u i≤R) :
    (∫ z:ι→ℝ,Real.exp (-r z/2))/(∫ z:ι→ℝ,Real.exp (-q z/2))≤Real.exp R := by
  let f:=fun z:ι→ℝ=>Real.exp (-r z/2)
  let g:=fun z:ι→ℝ=>Real.exp (-q z/2)
  have hf:StronglyMeasurable f:=by dsimp [f]; exact (by fun_prop : Measurable (fun z=>Real.exp (-r z/2))).stronglyMeasurable
  have hg:StronglyMeasurable g:=by dsimp [g]; exact (by fun_prop : Measurable (fun z=>Real.exp (-q z/2))).stronglyMeasurable
  change (∫ z,f z)/(∫ z,g z)≤_
  rw [←originalCommonGaussianRatio944 M hM f g hf hg]
  simp only [f,g,qform,rform]
  convert originalGaussianTiltBound944 u hu hu1 htrace using 3
  · ext z
    congr 1
    rw [←Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  · ext z
    congr 1
    rw [←Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _=>by ring)

#print axioms originalCommonGaussianChange944
#print axioms originalCommonGaussianRatio944
#print axioms originalPhysicalGaussianTilt944
end XuGap
