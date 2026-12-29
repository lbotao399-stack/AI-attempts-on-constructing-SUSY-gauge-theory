import XuGap.ActualOriginalWindowGaugeOneMoment
import XuGap.ActualOriginalWindowGaugeOneMean
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
variable (q:ℝ)(hq:0<q)
def originalShortGaussianOneMoment851 (n:ℕ):ℝ:=∫ x:ℝ,x^n*Real.exp (-(q/2)*x^2)
include hq in
/-- All polynomial moments of the literal original Gaussian factor
are integrable before any finite expansion or exchange of integration. -/
theorem originalShortGaussianPowIntegrable851 (n:ℕ):
    Integrable (fun x:ℝ=>x^n*Real.exp (-(q/2)*x^2)):=by
  have hh:=integrable_rpow_mul_exp_neg_mul_sq (show 0<q/2 by linarith) (s:=(n:ℝ)) (lt_of_lt_of_le (by norm_num :(-1:ℝ)<0) (by positivity :0≤(n:ℝ)))
  simpa only [Real.rpow_natCast] using hh
/-- Literal affine Gaussian coordinate factor: odd first moment zero
under actual real reflection, no independent mean. -/
theorem originalShortGaussianOneMean851:originalShortGaussianOneMoment851 q 1=0:=by
  simpa [originalShortGaussianOneMoment851] using actualWindowGaussianOneMean q
include hq in
/-- Gaussian integration by parts at arbitrary fixed degree, with the
same positive diagonal precision q and the same exact normalizer.
This is the 1D Wick recurrence, not an assumed Wick moment. -/
theorem originalShortGaussianOneRec851 (n:ℕ):
    q*originalShortGaussianOneMoment851 q (n+2)=((n+1:ℕ):ℝ)*originalShortGaussianOneMoment851 q n:=by
  have hI0:=originalShortGaussianPowIntegrable851 q hq n
  have hI1:=originalShortGaussianPowIntegrable851 q hq (n+1)
  have hI2:=originalShortGaussianPowIntegrable851 q hq (n+2)
  have hId:Integrable (fun x:ℝ=>((n+1:ℕ):ℝ)*(x^n*Real.exp (-(q/2)*x^2))-q*(x^(n+2)*Real.exp (-(q/2)*x^2))):=
    (hI0.const_mul _).sub (hI2.const_mul q)
  have hD(x:ℝ):HasDerivAt (fun y:ℝ=>y^(n+1)*Real.exp (-(q/2)*y^2))
      (((n+1:ℕ):ℝ)*(x^n*Real.exp (-(q/2)*x^2))-q*(x^(n+2)*Real.exp (-(q/2)*x^2))) x:=by
    have hx:=hasDerivAt_id x
    have hg:=((hx.pow 2).const_mul (-(q/2))).exp
    convert (hx.pow (n+1)).mul hg using 1
    simp [pow_succ]
    ring
  have hz:=integral_eq_zero_of_hasDerivAt_of_integrable hD hId hI1
  rw [integral_sub (hI0.const_mul _) (hI2.const_mul q),integral_const_mul,integral_const_mul] at hz
  unfold originalShortGaussianOneMoment851
  linarith
include hq in
/-- Same normalized fourth moment, 3 q^-2 times the actual source
normalizing integral. This is enough for the actual fixed 2/4 odd slab. -/
theorem originalShortGaussianOneFour851:
    originalShortGaussianOneMoment851 q 4=3/q^2*originalShortGaussianOneMoment851 q 0:=by
  have h2:=originalShortGaussianOneRec851 q hq 0
  have h4:=originalShortGaussianOneRec851 q hq 2
  norm_num at h2 h4
  field_simp
  nlinarith [congrArg (fun x:ℝ=>q*x) h4]
#print axioms originalShortGaussianPowIntegrable851
#print axioms originalShortGaussianOneRec851
#print axioms originalShortGaussianOneFour851
end
end XuGap.NativeSchwartz
