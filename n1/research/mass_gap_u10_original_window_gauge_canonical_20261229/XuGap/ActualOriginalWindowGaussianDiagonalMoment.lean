import XuGap.ActualOriginalWindowGaugeOneMoment
import XuGap.ActualOriginalWindowGaugeOneMean
import Mathlib.MeasureTheory.Integral.Pi
namespace XuGap
noncomputable section
open MeasureTheory
open scoped BigOperators
variable {ι:Type} [Fintype ι] [DecidableEq ι]
/-- Exact covariance of the same unit-scale finite diagonal Gaussian
from the actual original product Lebesgue law and its exact normalizer.
No covariance fit. The offdiagonal vanishes by the odd 1D integral. -/
theorem actualWindowGaussianDiagonalMoment (q:ι→ℝ) (hq:∀ i,0<q i) (i j:ι):
    (∫ z:ι→ℝ,z i*z j*(∏ k,Real.exp (-(q k/2)*(z k)^2)))=
      (if i=j then (q i)⁻¹ else 0)*(∏ k,∫ x:ℝ,Real.exp (-(q k/2)*x^2)):=by
  let g:=fun k:ι=>fun x:ℝ=>Real.exp (-(q k/2)*x^2)
  let f:=fun k:ι=>fun x:ℝ=>
    ((if k=i then x else 1)*(if k=j then x else 1))*g k x
  have hprod(z:ι→ℝ):z i*z j*(∏ k,g k (z k))=∏ k,f k (z k):=by
    simp only [f,Finset.prod_mul_distrib]
    simp
  change (∫ z:ι→ℝ,z i*z j*(∏ k,g k (z k)))=_
  simp_rw [hprod]
  rw [integral_fintype_prod_eq_prod ι (E:=fun _=>ℝ) f]
  by_cases hij:i=j
  · subst j
    have he(k:ι): (∫ x:ℝ,f k x)=(if k=i then (q i)⁻¹ else 1)*(∫ x:ℝ,g k x):=by
      by_cases h:k=i
      · subst k
        simp [f,g]
        have hh:=actualWindowGaussianOneMoment (q i) (hq i)
        apply (eq_inv_mul_iff_mul_eq₀ (hq i).ne').mpr
        simpa only [pow_two, neg_mul] using hh
      · simp [f,h]
    simp_rw [he]
    rw [Finset.prod_mul_distrib]
    simp [g]
  · have hz:∫ x:ℝ,f i x=0:=by simpa [f,g,hij] using actualWindowGaussianOneMean (q i)
    have hh:∏ k,∫ x:ℝ,f k x=0:=Finset.prod_eq_zero (Finset.mem_univ i) hz
    simp [hij,hh]
#print axioms actualWindowGaussianDiagonalMoment
end
end XuGap
