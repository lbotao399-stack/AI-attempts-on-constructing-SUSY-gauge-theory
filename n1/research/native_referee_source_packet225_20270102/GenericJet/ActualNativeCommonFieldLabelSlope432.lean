import ActualNativeCommonPathEvaluatedDerivativeBudget432
import Mathlib.Analysis.Calculus.MeanValue
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {I J Read X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]

/-- On the common convex weak chart, each genuine physical coefficient
has its own uniform independent-field Lipschitz price, before summation
of paths. The order of supremum and countable sum is never exchanged. -/
theorem actualNativeCommonFieldLabelSlope432(A:ActualCountableColorPath I J Read)(F:ActualNativePathField432 A X)
    (P:ActualNativeCommonPathJetEnvelope432 A)(s:Set X)(hs:Convex ℝ s)
    (hF:ActualNativeCommonFieldJetBound432 A F P s)
    (i:I)(j:J)(p:A.Path i j)(c d:Fin 3)(x y:X)(hx:x∈s)(hy:y∈s):
    ‖F i j p y c d-F i j p x c d‖≤P.e1 i j p c d*‖y-x‖:=by
  let f:=fun v:X=>F i j p v c d
  have hC:ContDiff ℝ 2 f:=hF.smooth i j p c d
  have hPrice(v:X)(hv:v∈s):‖fderiv ℝ f v‖≤P.e1 i j p c d:=
    (actualNativeLocalLineToFDerivPrice432 f v hC.contDiffAt (P.e1 i j p c d) (P.e2 i j p c d)
      (P.pos1 i j p c d) (P.pos2 i j p c d) (hF.first i j p c d v hv) (hF.second i j p c d v hv)).1
  exact hs.norm_image_sub_le_of_norm_fderiv_le (fun v _=>hC.differentiable (by norm_num) v) hPrice hx hy
#print axioms actualNativeCommonFieldLabelSlope432
end
end Step17Source.Occupied.Marked
