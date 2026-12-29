import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring
namespace XuGap
open MeasureTheory
noncomputable section
/-- Exact real unit-scale Gaussian second moment from the original
quadratic precision q>0. No independently chosen covariance. The
one-dimensional source is the actual diagonal Gaussian after
orthogonal diagonalization; integration by parts retains its
complete normalizer. -/
theorem actualWindowGaussianOneMoment (q:ℝ)(hq:0<q):
    q*(∫ x:ℝ,x^2*Real.exp (-(q/2)*x^2))=∫ x:ℝ,Real.exp (-(q/2)*x^2):=by
  have hq2:0<q/2:=by linarith
  have hI0:=integrable_exp_neg_mul_sq hq2
  have hI1:=integrable_mul_exp_neg_mul_sq hq2
  have hI2:Integrable (fun x:ℝ=>x^2*Real.exp (-(q/2)*x^2)):=by
    have hh:=integrable_rpow_mul_exp_neg_mul_sq hq2 (s:=((2:Nat):ℝ)) (by norm_num : (-1:ℝ)<((2:Nat):ℝ))
    simpa only [Real.rpow_natCast] using hh
  have hId:Integrable (fun x:ℝ=>Real.exp (-(q/2)*x^2)-q*(x^2*Real.exp (-(q/2)*x^2))):=
    hI0.sub (hI2.const_mul q)
  have hD(x:ℝ):HasDerivAt (fun t:ℝ=>t*Real.exp (-(q/2)*t^2))
      (Real.exp (-(q/2)*x^2)-q*(x^2*Real.exp (-(q/2)*x^2))) x:=by
    have hX:=hasDerivAt_id x
    have hQ:=((hX.pow 2).const_mul (-(q/2))).exp
    convert hX.mul hQ using 1
    simp
    ring
  have hzero:=integral_eq_zero_of_hasDerivAt_of_integrable hD hId hI1
  rw [integral_sub hI0 (hI2.const_mul q),integral_const_mul] at hzero
  linarith
#print axioms actualWindowGaussianOneMoment
end
end XuGap
