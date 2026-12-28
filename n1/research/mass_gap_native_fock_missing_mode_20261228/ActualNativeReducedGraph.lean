import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Star.Basic
namespace XuGap.ActualNativeReducedGraph
variable {A:Type*} [Ring A] [StarRing A]

/-- Exact algebra of the graph inverse on plus complement R and minus
Q. The graph variable X connects precisely these two projections.
G is the full inverse of 1+X*X, equal to I on discarded directions. -/
theorem plus_reduced_inverse
    (R X G:A) (hR:R*R=R)
    (hXs:star X*X*R=star X*X)
    (hRxs:R*(star X*X)=star X*X)
    (hG:(1+star X*X)*G=1):
    (R+star X*X)*(R*G*R)=R:=by
  calc
    _=R*((1+star X*X)*G)*R:=by
      have h1:R*(1+star X*X)=R+star X*X:=by rw [mul_add,mul_one,hRxs]
      rw [←h1]
      have h2:(R*(1+star X*X))*R=R*(1+star X*X):=by
        rw [h1,add_mul,hR,hXs]
      calc
        _ = ((R*(1+star X*X))*R)*G*R:=by noncomm_ring
        _ = _:=by rw [h2];noncomm_ring
    _=R:=by rw [hG,mul_one,hR]

theorem minus_reduced_inverse
    (Q X G:A) (hQ:Q*Q=Q) (hQx:Q*X=X) (hxsQ:star X*Q=star X)
    (hG:(1+star X*X)*G=1):
    (Q+X*star X)*(Q-X*G*star X)=Q:=by
  calc
    _=Q*Q+X*(star X*Q)-(Q*X)*G*star X-X*(star X*X)*G*star X:=by noncomm_ring
    _=Q+X*star X-X*((1+star X*X)*G)*star X:=by rw [hQ,hxsQ,hQx];noncomm_ring
    _=Q:=by rw [hG];noncomm_ring

end XuGap.ActualNativeReducedGraph
#print axioms XuGap.ActualNativeReducedGraph.plus_reduced_inverse
#print axioms XuGap.ActualNativeReducedGraph.minus_reduced_inverse
