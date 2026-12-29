import XuGap.ActualOriginalShortMeanQuadraticBound
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {i r:Type} [Fintype i] [Fintype r] [DecidableEq i]
/-- Actual selected precision includes the literal identity
completion on inactive tree coordinates. The original linear
stationary lift is active there, so the completion contributes
exactly zero to (10.31), not a discarded extra density. -/
theorem actualOriginalShortAffineCompletion
    (L:Matrix r i ℝ) (Pact:Matrix i i ℝ) (aLin:i→ℝ)
    (hPact:Pact.mulVec aLin=aLin):
    (L.transpose*L+1-Pact).mulVec aLin=(L.transpose*L).mulVec aLin:=by
  simp only [Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,hPact,add_sub_cancel_right]
/-- Actual complete local no-hole/cut row residual at one selected
principal-window coordinate. Every crossing row with L k j≠0 is
paid, including rows whose endpoint lies outside the projected
coordinate patch. Only contributing rows require small nonlinear
source; no global small-field assumption on unselected rows.
Original uncut flat cancellation (10.28) after truncation has
its own genuine tail t ε, which is retained. -/
theorem actualOriginalShortLocalAffineResidual
    (L L0:Matrix r i ℝ) (A Pact:Matrix i i ℝ) (j aLin:i→ℝ) (f f1:r→ℝ)
    (hA:A=L.transpose*L+1-Pact) (hj:j=L.transpose.mulVec f)
    (hPact:Pact.mulVec aLin=aLin)
    (O:Set i) (t ε cD cA cF cL:ℝ)
    (ht:0≤t) (hε:0≤ε) (hD:0≤cD) (hA':0≤cA) (hF:0≤cF)
    (hLin:∀ k,|aLin k|≤cA*t)
    (hL:∀ k∈O,∑ l,|L l k|≤cL)
    (hDel:∀ k∈O,∀ l,L l k≠0→∑ p,|(L-L0) l p|≤cD*t)
    (hFrem:∀ k∈O,∀ l,L l k≠0→|(f-f1) l|≤cF*t^2)
    (hflat:∀ k∈O,∀ l,L l k≠0→|(L0.mulVec aLin+f1) l|≤ε*t)
    (k:i) (hk:k∈O):
    |(A.mulVec aLin+j) k|≤cL*(ε*t+(cD*cA+cF)*t^2):=by
  let v:=L.mulVec aLin+f
  have he:A.mulVec aLin+j=L.transpose.mulVec v:=by
    rw [hA,actualOriginalShortAffineCompletion L Pact aLin hPact,hj]
    simp only [v,Matrix.mulVec_add,Matrix.mulVec_mulVec]
  have hv(l:r)(hl:L l k≠0):|v l|≤ε*t+(cD*cA+cF)*t^2:=by
    have hrow:|(L-L0).mulVec aLin l|≤(cD*t)*(cA*t):=by
      change |∑ p,(L-L0) l p*aLin p|≤_
      calc
        _≤∑ p,|(L-L0) l p*aLin p|:=Finset.abs_sum_le_sum_abs _ _
        _≤∑ p,|(L-L0) l p| * (cA*t):=by
          apply Finset.sum_le_sum
          intro p _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hLin p) (abs_nonneg _)
        _=(∑ p,|(L-L0) l p|)*(cA*t):=by rw [Finset.sum_mul]
        _≤_:=mul_le_mul_of_nonneg_right (hDel k hk l hl) (mul_nonneg hA' ht)
    have hde:v=(L0.mulVec aLin+f1)+((L-L0).mulVec aLin+(f-f1)):=by
      simp only [v,Matrix.sub_mulVec];abel
    rw [hde]
    change |(L0.mulVec aLin+f1) l+((L-L0).mulVec aLin l+(f-f1) l)|≤_
    calc
      _≤|(L0.mulVec aLin+f1) l|+|(L-L0).mulVec aLin l+(f-f1) l|:=abs_add_le _ _
      _≤ε*t+(|(L-L0).mulVec aLin l|+|(f-f1) l|):=
        add_le_add (hflat k hk l hl) (abs_add_le _ _)
      _≤ε*t+((cD*t)*(cA*t)+cF*t^2):=add_le_add_left (add_le_add hrow (hFrem k hk l hl)) _
      _=_:=by ring
  have hvn:0≤ε*t+(cD*cA+cF)*t^2:=add_nonneg (mul_nonneg hε ht)
    (mul_nonneg (add_nonneg (mul_nonneg hD hA') hF) (sq_nonneg _))
  rw [he]
  change |∑ l,L l k*v l|≤_
  calc
    _≤∑ l,|L l k*v l|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ l,|L l k| * (ε*t+(cD*cA+cF)*t^2):=by
      apply Finset.sum_le_sum
      intro l _
      by_cases hl:L l k=0
      · simp [hl]
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hv l hl) (abs_nonneg _)
    _=(∑ l,|L l k|)*(ε*t+(cD*cA+cF)*t^2):=by rw [Finset.sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right (hL k hk) hvn
#print axioms actualOriginalShortAffineCompletion
#print axioms actualOriginalShortLocalAffineResidual
end
end XuGap
