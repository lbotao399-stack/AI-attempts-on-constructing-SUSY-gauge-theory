import ActualNativeCommonLabelDifferenceBudget432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {I J Read X Y:Type}[NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup Y][NormedSpace ℝ Y]

def actualNativePathFieldPullback432(A:ActualCountableColorPath I J Read)(f:ActualNativePathField432 A X)(L:Y→L[ℝ]X):
    ActualNativePathField432 A Y:=fun i j p y=>f i j p (L y)

/-- Actual fixed-label pullback along a true contractive real linear map,
particularly the three coordinate projections of the physical product
chart. No label or price changes and no independent derivative fit. -/
theorem ActualNativeCommonFieldJetBound432.pullback {A:ActualCountableColorPath I J Read}{f:ActualNativePathField432 A X}
    {P:ActualNativeCommonPathJetEnvelope432 A}{s:Set X}(hf:ActualNativeCommonFieldJetBound432 A f P s)
    (L:Y→L[ℝ]X)(hL:‖L‖≤1)(t:Set Y)(ht:MapsTo L t s):
    ActualNativeCommonFieldJetBound432 A (actualNativePathFieldPullback432 A f L) P t:=by
  have hu(u:Y)(hu:‖u‖≤1):‖L u‖≤1:= (L.le_opNorm u).trans (by nlinarith [norm_nonneg L,norm_nonneg u])
  constructor
  · intro i j p c d
    exact (hf.smooth i j p c d).comp L.contDiff
  · intro i j p c d y hy
    exact hf.value i j p c d (L y) (ht hy)
  · intro i j p c d y hy u hunit
    change ‖deriv (fun r:ℝ=>f i j p (L (y+r•u)) c d) 0‖≤P.e1 i j p c d
    simp only [map_add,map_smul]
    exact hf.first i j p c d (L y) (ht hy) (L u) (hu u hunit)
  · intro i j p c d y hy u hunit
    change ‖iteratedDeriv 2 (fun r:ℝ=>f i j p (L (y+r•u)) c d) 0‖≤P.e2 i j p c d
    simp only [map_add,map_smul]
    exact hf.second i j p c d (L y) (ht hy) (L u) (hu u hunit)
#print axioms ActualNativeCommonFieldJetBound432.pullback
end
end Step17Source.Occupied.Marked
