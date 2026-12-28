import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Algebra.InfiniteSum.Basic
namespace XuGap.NativeExactEndpointSum947
noncomputable section
open scoped BigOperators
variable {I L E:Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [CompleteSpace E]

/-- Exact fiber regroup for each true finite endpoint, including
all lifts; absolutely summable field input. -/
theorem exact_endpoint_sum (idx:L→I) (f:L→E) (hf:Summable (fun r=>‖f r‖)):
    (∑ y:I,∑' r:L,if idx r=y then f r else 0)=∑' r:L,f r:=by
  let g (y:I) (r:L):E:=if idx r=y then f r else 0
  have hs (y:I):Summable (g y):=by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hf
    intro r
    unfold g
    split <;> simp
  change (∑ y:I,∑' r:L,g y r)=_
  rw [←Summable.tsum_finsetSum (fun y _=>hs y)]
  apply tsum_congr
  intro r
  rw [Finset.sum_eq_single (idx r)]
  · simp [g]
  · intro y hy hne
    simp [g,Ne.symm hne]
  · simp

end
end XuGap.NativeExactEndpointSum947
#print axioms XuGap.NativeExactEndpointSum947.exact_endpoint_sum
