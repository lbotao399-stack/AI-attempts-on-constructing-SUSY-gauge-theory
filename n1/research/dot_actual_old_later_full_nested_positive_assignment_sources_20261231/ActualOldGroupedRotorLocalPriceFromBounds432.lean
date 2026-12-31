import ActualOldGroupedRotorLocalDerivativePrice432

/-! Concrete original fixed-rotor derivative budget populated
from the ACTUAL H/Tcut/R block derivative constants. The
numerical derivative vanishes outside the true propagation
ball as a derivative of an identically zero physical block,
not from a test on its value. Actual per-block smoothness and
fixed uniform norm derivative receipts are the only inputs. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldGroupedRotorH_offRange432
    (U:Config n)(e:Link n)(a:Fin 3)(x y:Site n)(h:¬actualOldRouteReach432 x y 1):
    actualOldGroupedRotorH432 U e a x y=(fun _=>0):=by
  funext τ
  exact (actualOldWilsonHRange432 (n:=n)).zero ((colorRotation e a).flow.move τ U) x y h

theorem actualOldGroupedRotorT_offRange432
    (k:ℕ)(U:Config n)(e:Link n)(a:Fin 3)(x y:Site n)(h:¬actualOldRouteReach432 x y (2*k)):
    actualOldGroupedRotorT432 k U e a x y=(fun _=>0):=by
  funext τ
  have hRange:ActualOldBlockRange432 (fun V=>(slack (wilsonH V))^k) (2*k):=by
    simpa [Nat.mul_comm] using (actualOldSlackRange432 (n:=n)).pow k
  unfold actualOldGroupedRotorT432 actualOldGroupedTBlock
  rw [hRange.zero ((colorRotation e a).flow.move τ U) x y h,smul_zero]

theorem actualOldGroupedRotorR_offRange432
    (r:ℕ)(U:Config n)(e:Link n)(a:Fin 3)(x y:Site n)(h:¬actualOldRouteReach432 x y (2*r)):
    actualOldGroupedRotorR432 r U e a x y=(fun _=>0):=by
  funext τ
  have hRange:ActualOldBlockRange432 (fun V=>(slack (wilsonH V))^r) (2*r):=by
    simpa [Nat.mul_comm] using (actualOldSlackRange432 (n:=n)).pow r
  exact hRange.zero ((colorRotation e a).flow.move τ U) x y h

/-- Conservative actual fixed derivative bound of original
grouped radial cutoff. M is the true uniform upper bound for
the derivative of its one fixed χ function. -/
def actualOldGroupedRotorTCutDerivativeCap432(k:ℕ)(M:ℝ):ℝ:=
  (1+2*M*(48*(1023/1024:ℝ)^(2*k)))*(12*(k:ℝ)*2^k)

/-- Direct literal original structural ball price for every
physical rotor derivative; row constants from actual native
route cardinality, with no extra lattice volume. -/
def actualOldGroupedRotorLocalPriceFromBounds432
    (k:ℕ)(U:Config n)(e:Link n)(a:Fin 3)(M:ℝ)(hM:0≤M)
    (hHdiff:∀x y τ,DifferentiableAt ℝ (actualOldGroupedRotorH432 U e a x y) τ)
    (hTdiff:∀x y τ,DifferentiableAt ℝ (actualOldGroupedRotorT432 k U e a x y) τ)
    (hRdiff:∀r:Fin k,∀x y τ,DifferentiableAt ℝ (actualOldGroupedRotorR432 r.val U e a x y) τ)
    (hHbound:∀x y τ,‖deriv (actualOldGroupedRotorH432 U e a x y) τ‖≤48)
    (hTbound:∀x y τ,‖deriv (actualOldGroupedRotorT432 k U e a x y) τ‖≤
      actualOldGroupedRotorTCutDerivativeCap432 k M)
    (hRbound:∀r:Fin k,∀x y τ,‖deriv (actualOldGroupedRotorR432 r.val U e a x y) τ‖≤
      12*(r.val:ℝ)*2^r.val):
    ActualOldGroupedRotorLocalDerivativePrice432 k U e a where
  Hprice:=actualOldRawGroupedBallPrice432 1 48
  Tprice:=actualOldRawGroupedBallPrice432 (2*k) (actualOldGroupedRotorTCutDerivativeCap432 k M)
  Rprice:=fun r=>actualOldRawGroupedBallPrice432 (2*r.val) (12*(r.val:ℝ)*2^r.val)
  Hrow:=3^4*48
  Trow:=(4*k+1:ℝ)^4*actualOldGroupedRotorTCutDerivativeCap432 k M
  Rrow:=(4*k+1:ℝ)^4*(12*(k:ℝ)*2^k)
  Hdiff:=hHdiff
  Tdiff:=hTdiff
  Rdiff:=hRdiff
  Hbound:=by
    intro x y τ
    by_cases h:y∈actualOldRawBall432 x 1
    · simpa [actualOldRawGroupedBallPrice432,h] using hHbound x y τ
    · rw [actualOldGroupedRotorH_offRange432 U e a x y (by simpa [actualOldRawBall432] using h)]
      simp [actualOldRawGroupedBallPrice432,h]
  Tbound:=by
    intro x y τ
    by_cases h:y∈actualOldRawBall432 x (2*k)
    · simpa [actualOldRawGroupedBallPrice432,h] using hTbound x y τ
    · rw [actualOldGroupedRotorT_offRange432 k U e a x y (by simpa [actualOldRawBall432] using h)]
      simp [actualOldRawGroupedBallPrice432,h]
  Rbound:=by
    intro r x y τ
    by_cases h:y∈actualOldRawBall432 x (2*r.val)
    · simpa [actualOldRawGroupedBallPrice432,h] using hRbound r x y τ
    · rw [actualOldGroupedRotorR_offRange432 r.val U e a x y (by simpa [actualOldRawBall432] using h)]
      simp [actualOldRawGroupedBallPrice432,h]
  HrowBound:=by
    intro x
    exact actualOldRawGroupedBallPrice_row432 1 48 (by norm_num) x
  TrowBound:=by
    intro x
    have h:=actualOldRawGroupedBallPrice_row432 (2*k) (actualOldGroupedRotorTCutDerivativeCap432 k M)
      (by unfold actualOldGroupedRotorTCutDerivativeCap432;positivity) x
    convert h using 1 <;> push_cast <;> ring
  RrowBound:=by
    intro r x
    have h:=actualOldRawGroupedBallPrice_row432 (2*r.val) (12*(r.val:ℝ)*2^r.val) (by positivity) x
    have hl:(r.val:ℝ)≤k:=by exact_mod_cast r.isLt.le
    refine h.trans ?_
    push_cast
    gcongr
  hrow:=by positivity
  trow:=by unfold actualOldGroupedRotorTCutDerivativeCap432;positivity
  rrow:=by positivity

end
end XuGap.ActualMicroscopicRowsU01
