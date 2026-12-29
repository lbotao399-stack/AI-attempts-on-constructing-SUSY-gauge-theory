import XuGap.ActualStationaryNativePhysicalPath948

/-! Literal original physical forward-link query roster for every
native reflected signed path, including reversal. The true original
color transport depends exactly on these link reads. Averaged
coordinate orders keep the individual path labels; comparison
terms retain both concatenated paths AND the direct path. -/
noncomputable section
namespace XuGap.ActualStationaryNativePhysicalQueries948
open scoped BigOperators
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config Site)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeTorusWeight (torusShift indexLength_add_le)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeAxisOrder
open XuGap.ActualNativeOrderAverage
open XuGap.ActualNativeOrderedTransport
open XuGap.ActualStationaryNativePhysicalStep948
open XuGap.ActualStationaryNativePhysicalPath948
open XuGap.ActualNativeSpinColorLift

variable {n:ℕ} [NeZero n]
def orderQueries (x:FlatSite n) (r:Index) (σ:AxisOrder):List (Query n):=
  pathQueries x (orderWord r σ)

theorem order_query_length (x:FlatSite n) (r:Index) (σ:AxisOrder):
    ((orderQueries x r σ).length:ℝ)=indexLength r:=by
  rw [orderQueries,pathQueries_length,orderWord_length]

theorem actual_order_query_eq (A B:Config n) (x:FlatSite n) (r:Index)
    (h:∀σ q,q∈orderQueries x r σ→A q=B q):
    physicalOrderTransport n (nativeU A) x r=physicalOrderTransport n (nativeU B) x r:=by
  rw [physicalOrderTransport_color,physicalOrderTransport_color]
  unfold matrixOrderTransport
  apply congrArg colorLift
  apply congrArg ((1/24:ℂ) • ·)
  apply Finset.sum_congr rfl
  intro σ _
  exact actual_path_query_eq A B x (orderWord r σ) (h σ)

def compareQueries (x:FlatSite n) (r s:Index) (σ τ ν:AxisOrder):List (Query n):=
  orderQueries x r σ++orderQueries (torusShift n x r) s τ++orderQueries x (r+s) ν

def compareMatrix (A:Config n) (x:FlatSite n) (r s:Index) (σ τ ν:AxisOrder):ColorMat:=
  matrixGridPath n (nativeU A) x (orderWord r σ)*
    matrixGridPath n (nativeU A) (torusShift n x r) (orderWord s τ)-
    matrixGridPath n (nativeU A) x (orderWord (r+s) ν)

theorem compare_query_length (x:FlatSite n) (r s:Index) (σ τ ν:AxisOrder):
    ((compareQueries x r s σ τ ν).length:ℝ)≤2*(indexLength r+indexLength s):=by
  simp only [compareQueries,List.length_append,Nat.cast_add,order_query_length]
  linarith [indexLength_add_le r s]

theorem compare_query_eq (A B:Config n) (x:FlatSite n) (r s:Index) (σ τ ν:AxisOrder)
    (h:∀ q∈compareQueries x r s σ τ ν,A q=B q):
    compareMatrix A x r s σ τ ν=compareMatrix B x r s σ τ ν:=by
  have h1:∀ q∈orderQueries x r σ,A q=B q:=by
    intro q hq;exact h q (by simp only [compareQueries,List.mem_append]; tauto)
  have h2:∀ q∈orderQueries (torusShift n x r) s τ,A q=B q:=by
    intro q hq;exact h q (by simp only [compareQueries,List.mem_append]; tauto)
  have h3:∀ q∈orderQueries x (r+s) ν,A q=B q:=by
    intro q hq;exact h q (by simp only [compareQueries,List.mem_append]; tauto)
  unfold compareMatrix
  rw [actual_path_query_eq A B _ _ h1,actual_path_query_eq A B _ _ h2,actual_path_query_eq A B _ _ h3]

end XuGap.ActualStationaryNativePhysicalQueries948
end
#print axioms XuGap.ActualStationaryNativePhysicalQueries948.order_query_length
#print axioms XuGap.ActualStationaryNativePhysicalQueries948.actual_order_query_eq
#print axioms XuGap.ActualStationaryNativePhysicalQueries948.compare_query_length
#print axioms XuGap.ActualStationaryNativePhysicalQueries948.compare_query_eq
