import XuGap.ActualOriginalShortLocalAffineResidual
import XuGap.OriginalRemotePrediction944
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {i r:Type} [Fintype i] [Fintype r] [DecidableEq i]
/-- Actual selected window mean (10.19), including every crossing
row, has the original remote (10.29) remainder in physical weak
units. The cut flat residual εt and actual selected inverse tail
D t are independent real errors retained in the same physical window.
No need to assume smallness of any outside residual. -/
theorem actualOriginalShortWindowMeanBound
    (L L0:Matrix r i ℝ) (A Pact R:Matrix i i ℝ) (j aLin:i→ℝ) (f f1:r→ℝ)
    (hA:A=L.transpose*L+1-Pact) (hAs:A.transpose=A)
    (hj:j=L.transpose.mulVec f) (hPact:Pact.mulVec aLin=aLin)
    (O:i→Finset i) (hR:∀ i k,k∉O i→R k i=0)
    (t ε cD cA cF cL K D:ℝ)
    (ht:0≤t) (hε:0≤ε) (hD:0≤cD) (hA':0≤cA) (hF:0≤cF) (hL':0≤cL)
    (hLin:∀ k,|aLin k|≤cA*t)
    (hL:∀ x k,k∈O x→∑ l,|L l k|≤cL)
    (hDel:∀ x k,k∈O x→∀ l,L l k≠0→∑ p,|(L-L0) l p|≤cD*t)
    (hFrem:∀ x k,k∈O x→∀ l,L l k≠0→|(f-f1) l|≤cF*t^2)
    (hflat:∀ x k,k∈O x→∀ l,L l k≠0→|(L0.mulVec aLin+f1) l|≤ε*t)
    (hr:∀ k,∑ l,|R l k|≤K) (he:∀ k,∑ l,|(A*R-1) l k|≤D):
    ∀ k,|(-R.transpose.mulVec j-aLin) k| ≤
      K*cL*(ε*t+(cD*cA+cF)*t^2)+D*(cA*t):=by
  let δ:=cL*(ε*t+(cD*cA+cF)*t^2)
  have hδ:0≤δ:=mul_nonneg hL' (add_nonneg (mul_nonneg hε ht)
    (mul_nonneg (add_nonneg (mul_nonneg hD hA') hF) (sq_nonneg _)))
  have hlocal:∀ x k,k∈O x→|(A.mulVec aLin+j) k|≤δ:=by
    intro x k hk
    exact actualOriginalShortLocalAffineResidual L L0 A Pact j aLin f f1 hA hj hPact (↑(O x):Set i)
      t ε cD cA cF cL ht hε hD hA' hF hLin
      (hL x) (hDel x) (hFrem x) (hflat x) k hk
  have h:=originalRemotePredictionBound944 A R hAs j aLin O hR K D (cA*t) δ
    (mul_nonneg hA' ht) hδ hr he hLin hlocal
  intro k
  have hh:=h k
  change |(-R.transpose.mulVec j-aLin) k|≤K*δ+D*(cA*t) at hh
  simpa [δ,mul_assoc] using hh
#print axioms actualOriginalShortWindowMeanBound
end
end XuGap
