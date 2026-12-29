import XuGap.OriginalMarkedTilt944
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-! Actual Spin Gaussian §3 determinant reduction after whitening
and orthogonal diagonalization of the SAME covariance C_I and
tilt 16 C_I^{1/2} M C_I^{1/2}. Here λ_i are its actual eigenvalues.
Finite product Gaussian integral is exact; the physical
covariance and its diagonalizing comparison are upstream. -/
namespace XuGap
open MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem originalGaussianSeparated944 {ι:Type} [Fintype ι] (b:ι→ℝ) :
    (∫ z:ι→ℝ, Real.exp (∑ i,-b i*(z i)^2)) =
      ∏ i,Real.sqrt (Real.pi/b i) := by
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod ι (E:=fun _=>ℝ) (fun i z=>Real.exp (-b i*z^2))]
  simp_rw [integral_gaussian]

theorem originalGaussianOneRatio944 {u:ℝ} (hu:u<1) :
    Real.sqrt (Real.pi/((1-u)/2))/Real.sqrt (Real.pi/(1/2)) =
    (1-u)^(-(1/2:ℝ)) := by
  have h:0<1-u:=by linarith
  have hp:0<Real.pi:=Real.pi_pos
  rw [←Real.sqrt_div (by positivity : 0≤Real.pi/((1-u)/2))]
  have e:Real.pi/((1-u)/2)/(Real.pi/(1/2))=(1-u)⁻¹:=by
    field_simp [hp.ne',h.ne']; ring
  rw [e,Real.sqrt_eq_rpow,Real.inv_rpow h.le,←Real.rpow_neg h.le]

theorem originalGaussianTiltRatio944 {ι:Type} [Fintype ι] (u:ι→ℝ)
    (hu:∀ i,u i<1) :
    (∫ z:ι→ℝ, Real.exp (∑ i,-((1-u i)/2)*(z i)^2))/
      (∫ z:ι→ℝ, Real.exp (∑ i,-(1/2:ℝ)*(z i)^2)) =
        ∏ i,(1-u i)^(-(1/2:ℝ)) := by
  rw [originalGaussianSeparated944 (fun i=>(1-u i)/2),originalGaussianSeparated944 (fun _=>(1/2:ℝ))]
  rw [←Finset.prod_div_distrib]
  exact Finset.prod_congr rfl (fun i _=>originalGaussianOneRatio944 (hu i))

theorem originalGaussianTiltBound944 {ι:Type} [Fintype ι] (u:ι→ℝ)
    (hu:∀ i,0≤u i) (hu1:∀ i,u i≤1/2) {R:ℝ} (htrace:∑ i,u i≤R) :
    (∫ z:ι→ℝ,Real.exp (∑ i,-((1-u i)/2)*(z i)^2))/
      (∫ z:ι→ℝ,Real.exp (∑ i,-(1/2:ℝ)*(z i)^2))≤Real.exp R := by
  rw [originalGaussianTiltRatio944 u (fun i=>lt_of_le_of_lt (hu1 i) (by norm_num))]
  exact originalJointTilt944 u hu hu1 htrace

#print axioms originalGaussianSeparated944
#print axioms originalGaussianOneRatio944
#print axioms originalGaussianTiltRatio944
#print axioms originalGaussianTiltBound944
end XuGap
