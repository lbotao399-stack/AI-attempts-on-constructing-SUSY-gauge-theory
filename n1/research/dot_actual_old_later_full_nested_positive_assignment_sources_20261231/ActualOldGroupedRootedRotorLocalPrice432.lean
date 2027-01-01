import ActualOldRawRotorReadRootPrice432
import ActualOldGroupedPhysicalDStrikeActual432

/-! Rooted actual old physical rotor local derivative price.
Tighter than the earlier row-only price: derivative coefficient
retains its true struck stored-link read. This gives finite
total rooted derivative mass before summing a full E2 trace.
No new physical cutoff or scalar law. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldRawGroupedBallPrice_col432(R:ℕ)(C:ℝ)(hC:0≤C)(y:Site n):
    (∑x:Site n,actualOldRawGroupedBallPrice432 R C x y)≤(2*R+1:ℝ)^4*C:=by
  classical
  have he:∀x:Site n,x∈actualOldRawBall432 y R↔y∈actualOldRawBall432 x R:=by
    intro x
    simp only [actualOldRawBall432,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨actualOldRawReach_symm432 y x R,actualOldRawReach_symm432 x y R⟩
  simp_rw [actualOldRawGroupedBallPrice432,←he]
  exact actualOldRawGroupedBallPrice_row432 R C hC y

theorem actualOldRootedDerivativeBlockPrice_row432(R:ℕ)(C:ℝ)(hC:0≤C)(e:Link n)(x:Site n):
    (∑y:Site n,actualOldRootedDerivativeBlockPrice432 R C e x y)≤(2*R+1:ℝ)^4*C:=by
  by_cases h:e∈actualOldAllRouteReads x R
  · simpa [actualOldRootedDerivativeBlockPrice432,h] using actualOldRawGroupedBallPrice_row432 R C hC x
  · simp [actualOldRootedDerivativeBlockPrice432,h];positivity

theorem actualOldGroupedRotorH_outsideRead432(U:Config n)(e:Link n)(a:Fin 3)
    (x y:Site n)(h:e∉actualOldAllRouteReads x 1):
    actualOldGroupedRotorH432 U e a x y=(fun _=>actualOldSiteBlock (wilsonH U) x y):=
  actualOldRawBlockRotorOutside432 wilsonH 1 (actualOldWilsonHRange432 (n:=n)) U e a x y h

theorem actualOldGroupedRotorR_outsideRead432(r:ℕ)(U:Config n)(e:Link n)(a:Fin 3)
    (x y:Site n)(h:e∉actualOldAllRouteReads x (2*r)):
    actualOldGroupedRotorR432 r U e a x y=
      (fun _=>actualOldSiteBlock ((slack (wilsonH U))^r) x y):=by
  have hRange:ActualOldBlockRange432 (fun V=>(slack (wilsonH V))^r) (2*r):=by
    simpa [Nat.mul_comm] using (actualOldSlackRange432 (n:=n)).pow r
  exact actualOldRawBlockRotorOutside432 _ _ hRange U e a x y h

theorem actualOldGroupedRotorT_outsideRead432(k:ℕ)(U:Config n)(e:Link n)(a:Fin 3)
    (x y:Site n)(h:e∉actualOldAllRouteReads x (2*k)):
    actualOldGroupedRotorT432 k U e a x y=
      (fun _=>actualOldGroupedTBlock k (actualOldGroupedCutoff k) U x y):=by
  funext τ
  have he:=congrFun (actualOldGroupedRotorR_outsideRead432 k U e a x y h) τ
  unfold actualOldGroupedRotorR432 at he
  unfold actualOldGroupedRotorT432 actualOldGroupedTBlock
  rw [he]

/-- Same actual derivative local source, tightened by its
literal complete struck stored-link read. All previous
unstruck block and true scalar derivative constants remain
unchanged. Only positive derivative prices are smaller. -/
def actualOldGroupedRotorRootedLocalPrice432(k:ℕ)(U:Config n)(e:Link n)(a:Fin 3):
    ActualOldGroupedRotorLocalDerivativePrice432 k U e a :=
  let P:=actualOldGroupedRotorLocalPriceActual432 k U e a
  {P with
    Hprice:=actualOldRootedDerivativeBlockPrice432 1 48 e
    Tprice:=actualOldRootedDerivativeBlockPrice432 (2*k)
      (actualOldGroupedRotorTCutDerivativeCap432 k (actualOldGroupedCutoffM432 k)) e
    Rprice:=fun r=>actualOldRootedDerivativeBlockPrice432 (2*r.val) (12*(r.val:ℝ)*2^r.val) e
    Hbound:=by
      intro x y τ
      by_cases h:e∈actualOldAllRouteReads x 1
      · simpa [actualOldRootedDerivativeBlockPrice432,h,P,actualOldGroupedRotorLocalPriceActual432,
          actualOldGroupedRotorLocalPriceFromBounds432] using P.Hbound x y τ
      · rw [actualOldGroupedRotorH_outsideRead432 U e a x y h]
        simp [actualOldRootedDerivativeBlockPrice432,h]
    Tbound:=by
      intro x y τ
      by_cases h:e∈actualOldAllRouteReads x (2*k)
      · simpa [actualOldRootedDerivativeBlockPrice432,h,P,actualOldGroupedRotorLocalPriceActual432,
          actualOldGroupedRotorLocalPriceFromBounds432] using P.Tbound x y τ
      · rw [actualOldGroupedRotorT_outsideRead432 k U e a x y h]
        simp [actualOldRootedDerivativeBlockPrice432,h]
    Rbound:=by
      intro r x y τ
      by_cases h:e∈actualOldAllRouteReads x (2*r.val)
      · simpa [actualOldRootedDerivativeBlockPrice432,h,P,actualOldGroupedRotorLocalPriceActual432,
          actualOldGroupedRotorLocalPriceFromBounds432] using P.Rbound r x y τ
      · rw [actualOldGroupedRotorR_outsideRead432 r.val U e a x y h]
        simp [actualOldRootedDerivativeBlockPrice432,h]
    HrowBound:=fun x=>actualOldRootedDerivativeBlockPrice_row432 1 48 (by norm_num) e x
    TrowBound:=by
      intro x
      have h:=actualOldRootedDerivativeBlockPrice_row432 (2*k)
        (actualOldGroupedRotorTCutDerivativeCap432 k (actualOldGroupedCutoffM432 k))
        (by unfold actualOldGroupedRotorTCutDerivativeCap432;positivity) e x
      convert h using 1 <;> simp [P,actualOldGroupedRotorLocalPriceActual432,
        actualOldGroupedRotorLocalPriceFromBounds432] <;> push_cast <;> ring
    RrowBound:=by
      intro r x
      have h:=actualOldRootedDerivativeBlockPrice_row432 (2*r.val) (12*(r.val:ℝ)*2^r.val)
        (by positivity) e x
      refine h.trans ?_
      simp [P,actualOldGroupedRotorLocalPriceActual432,actualOldGroupedRotorLocalPriceFromBounds432]
      have hl:(r.val:ℝ)≤k:=by exact_mod_cast r.isLt.le
      push_cast
      gcongr }

end
end XuGap.ActualMicroscopicRowsU01
