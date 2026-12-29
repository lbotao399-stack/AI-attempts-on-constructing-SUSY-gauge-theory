import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {τ:Type} [Fintype τ]
/-- The actual finite probability law of the original tree tag,
not a choice of a fitted full covariance. -/
def originalShortTagMean851 (p:τ→ℝ)(a:τ→ℂ):ℂ:=∑ t,(p t:ℂ)*a t
def originalShortTagCov851 (p:τ→ℝ)(a b:τ→ℂ):ℂ:=
  originalShortTagMean851 p (fun t=>a t*b t)-originalShortTagMean851 p a*originalShortTagMean851 p b
theorem originalShortTagMeanSub851 (p:τ→ℝ)(a b:τ→ℂ):
    originalShortTagMean851 p (fun t=>a t-b t)=originalShortTagMean851 p a-originalShortTagMean851 p b:=by
  simp only [originalShortTagMean851,mul_sub,Finset.sum_sub_distrib]
theorem originalShortTagMeanConst851 (p:τ→ℝ)(hp:∑ t,p t=1)(a:ℂ):
    originalShortTagMean851 p (fun _=>a)=a:=by
  unfold originalShortTagMean851
  rw [←Finset.sum_mul,←Complex.ofReal_sum,hp]
  simp
/-- Full tag-independent scalar can be subtracted in every block
without changing the mixed tag covariance. Thus two block errors
are both paid, not just one. -/
theorem originalShortTagCovCenter851 (p:τ→ℝ)(hp:∑ t,p t=1)
    (a b:τ→ℂ)(A B:ℂ):
    originalShortTagCov851 p a b=
    originalShortTagCov851 p (fun t=>a t-A) (fun t=>b t-B):=by
  unfold originalShortTagCov851
  rw [originalShortTagMeanSub851,originalShortTagMeanSub851,
      originalShortTagMeanConst851 p hp,originalShortTagMeanConst851 p hp]
  have hmul:originalShortTagMean851 p (fun t=>(a t-A)*(b t-B))=
      originalShortTagMean851 p (fun t=>a t*b t)-
      originalShortTagMean851 p a*B-A*originalShortTagMean851 p b+A*B:=by
    unfold originalShortTagMean851
    simp_rw [show ∀ t,(a t-A)*(b t-B)=a t*b t-a t*B-A*b t+A*B by intro t;ring,mul_add,mul_sub]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
    -- factor each deterministic slot from the same sum
    simp_rw [show ∀ t,(p t:ℂ)*(a t*B)=((p t:ℂ)*a t)*B by intro t;ring,
             show ∀ t,(p t:ℂ)*(A*b t)=A*((p t:ℂ)*b t) by intro t;ring]
    simp only [←Finset.sum_mul,←Finset.mul_sum]
    rw [←Complex.ofReal_sum,hp]
    simp
  rw [hmul]
  ring
#print axioms originalShortTagMeanConst851
#print axioms originalShortTagCovCenter851
end
end XuGap.NativeSchwartz
