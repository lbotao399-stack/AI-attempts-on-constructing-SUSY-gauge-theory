import ActualOldNativeFineContourGaugeContraction432
/-! Exact finite scalar rearrangement of the actual full color
contour convolution. F remains whole, no unfolding of physical
face coordinate products in the summation. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
open Matrix
noncomputable section
variable {F:Type}[Fintype F]
local notation "R"=>actualOldNativeAdjointReal432
local notation "Mat"=>Matrix (Fin 3) (Fin 3) ℝ
set_option maxHeartbeats 1000000
theorem actualOldNativeFineContourRawSumGauge432(g0:SU2)(g:F→SU2)(L L':F→Mat)
    (D:F→Fin 3→ℝ)(D':F→Fin 3→Fin 3→ℝ)(Rq:Fin 3→ℝ)(w:ℝ)(c:Fin 3)
    (hL:∀f,L' f=R g0*L f*(R (g f))ᵀ)
    (hD:∀f d,∑k:Fin 3,Rq k*D' f d k=(R (g f)*ᵥD f) d):
    (∑k:Fin 3,Rq k*(w*∑u:F×Fin 3,L' u.1 c u.2*D' u.1 u.2 k))=
      ∑k:Fin 3,adjColor g0 c k*(w*∑u:F×Fin 3,L u.1 k u.2*D u.1 u.2):=by
  let Z:=fun f:F=>fun d:Fin 3=>∑k:Fin 3,Rq k*D' f d k
  have hz:∀f,Z f=R (g f)*ᵥD f:=fun f=>funext (hD f)
  have hh:=congrFun (actualOldNativeFineContourGaugeContraction432 g0 g L L' D Z hL hz) c
  calc
    _=∑k:Fin 3,∑f:F,∑d:Fin 3,w*(L' f c d*(Rq k*D' f d k)):=by
      simp only [Fintype.sum_prod_type,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro k _
      apply Finset.sum_congr rfl;intro f _
      apply Finset.sum_congr rfl;intro d _;ring
    _=∑f:F,∑d:Fin 3,∑k:Fin 3,w*(L' f c d*(Rq k*D' f d k)):=by
      rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro f _;rw [Finset.sum_comm]
    _=w*(∑f:F,L' f*ᵥZ f) c:=by
      simp only [Finset.sum_apply,Matrix.mulVec,dotProduct,Z,Finset.mul_sum]
    _=w*(R g0*ᵥ(∑f:F,L f*ᵥD f)) c:=by rw [hh]
    _=_:=by
      simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,actualOldNativeAdjointReal432,Fintype.sum_prod_type,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro k _
      apply Finset.sum_congr rfl;intro f _
      apply Finset.sum_congr rfl;intro d _;ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFineContourRawSumGauge432
