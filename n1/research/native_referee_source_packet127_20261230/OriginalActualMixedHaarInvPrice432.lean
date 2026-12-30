import OriginalActualMixedHeldScalar432
import OriginalActualInverseOrderConstant432
import Mathlib.Tactic
/-! Exact protected Haar reciprocal every ordered mark: no independent
coefficient is used in the Bell score. A positive actual chart floor
and finite fixed-order derivative cap suffice. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualMixedHaarInvPrice432
open OriginalActualMixedHeldScalar432 OriginalActualInverseMixedExpBudget432
 OriginalActualInverseOrderConstant432
variable {M:Type*}
theorem actual_mixed_haar_inv_price (j:List M→ℝ)(l:List M)(m K:ℝ)(hm:0<m)
    (hK:0≤K)(hfloor:m≤j [])
    (hder:∀p,p≠[]→p.length≤l.length→|j p|≤K):
    |mixedScalarInv j l|≤max m⁻¹ (max 0 (fixedOrderConstant m⁻¹ K 1 1 l.length)):=by
  have hj0:0<j []:=hm.trans_le hfloor
  have hq:|(j [])⁻¹|≤m⁻¹:=by
    rw [abs_of_pos (inv_pos.mpr hj0)]
    exact inv_anti₀ hm hfloor
  by_cases hl:l=[]
  · subst l
    rw [mixedScalarInv_empty]
    exact hq.trans (le_max_left _ _)
  · have he:=actual_full_mixed_inverse_exponential (fun p=>scalarMatrix (j p))
      (scalarMatrix ((j [])⁻¹)) (fun _ _=>0) (fun _=>1)
      0 m⁻¹ K 1 1 1 0 l hl (by norm_num) (inv_nonneg.mpr hm.le) hK
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro;norm_num) (by intro;norm_num) (by intro;norm_num)
      (by intro;norm_num [Real.exp_zero]) (by intro;norm_num)
      (fun p hp hlen x y=>by simpa [scalarMatrix] using hder p hp hlen)
      (fun x y=>by simpa [scalarMatrix] using hq) (by intro; simp) () ()
    rw [actual_inverse_constant_order_only] at he
    have hbound:|mixedScalarInv j l|≤fixedOrderConstant m⁻¹ K 1 1 l.length:=by
      simpa [mixedScalarInv] using he
    exact (hbound.trans (le_max_right _ _)).trans (le_max_right _ _)
end XuGap.OriginalActualMixedHaarInvPrice432
#print axioms XuGap.OriginalActualMixedHaarInvPrice432.actual_mixed_haar_inv_price
