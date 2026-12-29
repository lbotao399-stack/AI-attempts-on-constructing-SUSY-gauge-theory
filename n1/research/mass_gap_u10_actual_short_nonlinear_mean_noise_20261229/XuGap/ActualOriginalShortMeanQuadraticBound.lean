import XuGap.ActualOriginalShortRowBound
namespace XuGap
noncomputable section
open Matrix
open scoped BigOperators Matrix
variable {i r:Type} [Fintype i] [Fintype r] [DecidableEq i]
/-- The original selected no-hole mean has a true quadratic weak
remainder, not a bound with an ambient lattice-volume factor or a
discarded noise term. The actual row/inverse absolute envelopes
and flat restoring source are the named original (10.18–10.28) data.
Window stationarity error remains e, paid at its own stated price. -/
theorem actualOriginalShortMeanQuadraticBound
    (L L0:Matrix r i ℝ) (Ai:Matrix i i ℝ)
    (f f1:r→ℝ) (aBar aLin e:i→ℝ)
    (hAi:Ai*(L.transpose*L)=1)
    (he:(L.transpose*L).mulVec aBar+L.transpose.mulVec f=e)
    (hflat:L0.mulVec aLin+f1=0)
    (t cD cA cF cE cL cI:ℝ)
    (ht:0≤t) (hD:0≤cD) (hA:0≤cA) (hF:0≤cF)
    (hE:0≤cE) (hL:0≤cL)
    (hDel:∀ k,∑ l,|(L-L0) k l|≤cD*t)
    (hALin:∀ k,|aLin k|≤cA*t)
    (hFrem:∀ k,|(f-f1) k|≤cF*t^2)
    (hErr:∀ k,|e k|≤cE*t^2)
    (hLrow:∀ k,∑ l,|L.transpose k l|≤cL)
    (hIrow:∀ k,∑ l,|Ai k l|≤cI) (k:i):
    |aBar k-aLin k|≤cI*(cE+cL*(cD*cA+cF))*t^2:=by
  let v:=(L-L0).mulVec aLin+(f-f1)
  have hv(j:r):|v j|≤(cD*cA+cF)*t^2:=by
    have hh:=actualOriginalShortRowBound (L-L0) aLin (cD*t) (cA*t)
      (mul_nonneg hA ht) hDel hALin j
    change |(L-L0).mulVec aLin j+(f-f1) j|≤_
    calc
      _≤|(L-L0).mulVec aLin j|+|(f-f1) j|:=abs_add_le _ _
      _≤(cD*t)*(cA*t)+cF*t^2:=add_le_add hh (hFrem j)
      _=_:=by ring
  have hvn:0≤(cD*cA+cF)*t^2:=mul_nonneg (add_nonneg (mul_nonneg hD hA) hF) (sq_nonneg _)
  let w:=e-L.transpose.mulVec v
  have hw(j:i):|w j|≤(cE+cL*(cD*cA+cF))*t^2:=by
    have hh:=actualOriginalShortRowBound L.transpose v cL _ hvn hLrow hv j
    change |e j-L.transpose.mulVec v j|≤_
    calc
      _≤|e j|+|L.transpose.mulVec v j|:=abs_sub _ _
      _≤cE*t^2+cL*((cD*cA+cF)*t^2):=add_le_add (hErr j) hh
      _=_:=by ring
  have hwn:0≤(cE+cL*(cD*cA+cF))*t^2:=mul_nonneg (add_nonneg hE (mul_nonneg hL (add_nonneg (mul_nonneg hD hA) hF))) (sq_nonneg _)
  have hres:=actualOriginalShortMeanResidual_exact L L0 Ai f f1 aBar aLin e hAi he hflat
  change aBar-aLin=Ai.mulVec w at hres
  have hout:=actualOriginalShortRowBound Ai w cI _ hwn hIrow hw k
  have hread:=congrFun hres k
  change aBar k-aLin k=Ai.mulVec w k at hread
  rw [hread]
  convert hout using 1; ring
#print axioms actualOriginalShortMeanQuadraticBound
end
end XuGap
