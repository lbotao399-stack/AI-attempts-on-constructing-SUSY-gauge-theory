import XuGap.ActualOriginalWindowGaussianDiagIntegrable
import Mathlib.Data.Matrix.Mul
namespace XuGap
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators Matrix
variable {ι:Type} [Fintype ι] [DecidableEq ι]
/-- Exact transformed centered unit Gaussian pair moments, using
actual finite product moments and all term integrability before
exchanging sums. For whitening x=M z this yields M M^T, not a
postulated covariance. -/
theorem actualWindowGaussianTransformedMoment (M:Matrix ι ι ℝ) (i j:ι):
    (∫ z:ι→ℝ,(M.mulVec z i)*(M.mulVec z j)*
      (∏ k,Real.exp (-(1/2:ℝ)*(z k)^2)))=
      (M*M.transpose) i j*(∏ _k:ι,∫ x:ℝ,Real.exp (-(1/2:ℝ)*x^2)):=by
  let g:=fun z:ι→ℝ=>∏ k,Real.exp (-(1/2:ℝ)*(z k)^2)
  let f:=fun k l=>fun z:ι→ℝ=>(M i k*M j l)*(z k*z l*g z)
  have hInt(k l:ι):Integrable (f k l):=
    (actualWindowGaussianDiagIntegrable (fun _=>1) (fun _=>zero_lt_one) k l).const_mul _
  have hIntSum(k:ι):Integrable (fun z:ι→ℝ=>∑ l:ι,f k l z):=
    integrable_finset_sum Finset.univ (fun l _=>hInt k l)
  have he(z:ι→ℝ):(M.mulVec z i)*(M.mulVec z j)*g z=∑ k:ι,∑ l:ι,f k l z:=by
    simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum,f]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  change (∫ z:ι→ℝ,(M.mulVec z i)*(M.mulVec z j)*g z)=_
  simp_rw [he]
  rw [integral_finset_sum Finset.univ (fun k _=>hIntSum k)]
  have he2(k:ι):(∫ z:ι→ℝ,∑ l:ι,f k l z)=∑ l:ι,∫ z:ι→ℝ,f k l z:=
    integral_finset_sum Finset.univ (fun l _=>hInt k l)
  simp_rw [he2,f,integral_const_mul]
  have hM(k l:ι):(∫ z:ι→ℝ,z k*z l*g z)=
      (if k=l then (1:ℝ) else 0)*(∏ a:ι,∫ x:ℝ,Real.exp (-(1/2:ℝ)*x^2)):=by
    simpa only [inv_one,g] using actualWindowGaussianDiagonalMoment (fun _=>1) (fun _=>zero_lt_one) k l
  simp_rw [hM]
  let Z:=∏ a:ι,∫ x:ℝ,Real.exp (-(1/2:ℝ)*x^2)
  have hh(k:ι):(∑ l:ι,M i k*M j l*((if k=l then (1:ℝ) else 0)*Z))=M i k*M j k*Z:=by
    simp_rw [←mul_assoc]
    rw [←Finset.sum_mul]
    simp [mul_ite,eq_comm]
  change (∑ k:ι,∑ l:ι,M i k*M j l*((if k=l then (1:ℝ) else 0)*Z))=_
  simp_rw [hh]
  rw [←Finset.sum_mul,Matrix.mul_apply]
  simp [Z]
#print axioms actualWindowGaussianTransformedMoment
end
end XuGap
