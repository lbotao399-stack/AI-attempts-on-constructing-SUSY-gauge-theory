import XuGap.ActualOriginalShortPhysicalCurlNoiseBound
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {i j:Type} [Fintype j]
/-- Literal weak curvature transport product: the nonlinear row
change multiplies a linear weak source, and actual source Taylor
error is read by the same full row, so both have t². This is the
actual source algebra behind the fine/coarse transported rows and
stationary target pullback of (10.7),(10.15). -/
theorem actualOriginalShortTransportedRowQuadratic
    (L L0:Matrix i j ℝ) (x x1:j→ℝ)
    (t cD cL cX cE:ℝ) (ht:0≤t) (hX:0≤cX) (hE:0≤cE)
    (hL:∀ k,∑ l,|L k l|≤cL)
    (hDel:∀ k,∑ l,|(L-L0) k l|≤cD*t)
    (hx:∀ l,|x1 l|≤cX*t) (he:∀ l,|x l-x1 l|≤cE*t^2)
    (k:i):
    |L.mulVec x k-L0.mulVec x1 k|≤(cD*cX+cL*cE)*t^2:=by
  have hDiff:L.mulVec x-L0.mulVec x1=(L-L0).mulVec x1+L.mulVec (x-x1):=by
    simp only [Matrix.sub_mulVec,Matrix.mulVec_sub]
    abel
  have h1:=actualOriginalShortRowBound (L-L0) x1 (cD*t) (cX*t) (mul_nonneg hX ht) hDel hx k
  have h2:=actualOriginalShortRowBound L (x-x1) cL (cE*t^2) (mul_nonneg hE (sq_nonneg _)) hL he k
  have hv:=congrFun hDiff k
  change L.mulVec x k-L0.mulVec x1 k=(L-L0).mulVec x1 k+L.mulVec (x-x1) k at hv
  rw [hv]
  exact (abs_add_le _ _).trans (by nlinarith [h1,h2])
#print axioms actualOriginalShortTransportedRowQuadratic
end
end XuGap
