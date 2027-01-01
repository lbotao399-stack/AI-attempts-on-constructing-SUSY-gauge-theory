import ActualOldWickTwoListCommonPrice432

/-! Actual corrected primitive weighted receipts directly fill the
common O/C price source (and hence p_next's hoo/hcp/hwo/hwp).
The actual positive per-term sup family is the original grouped
Curvature source, before color resolution. Native shape equality of
the continued path is the same fixed structural side/label recursion. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped BigOperators
noncomputable section
variable {I J Read:Type}{agree:Read→Prop}
variable {A B:PathMatrix I J}{ra:ActualPathReadRegistry432 A Read}
variable {rb:ActualPathReadRegistry432 B Read}
variable (h:ActualFinitePathReadAgreement432 ra rb agree)
variable (p:∀i j,A.Path i j→ℝ)

structure ActualOldPrimitiveWeightedReceipt432 where
  nonneg:∀i j q,0≤p i j q
  weightOne:∀i j q,1≤A.weight i j q
  weighted:∀i j q,‖B.coef i j (h.shape i j q)‖*A.weight i j q≤p i j q

def ActualOldPrimitiveWeightedReceipt432.bound
    (R:ActualOldPrimitiveWeightedReceipt432 h p):
    ActualOldPathCarrierBound432 (actualOldPriceCarrier432 A p) B:=
  actualOldPrimitiveWeightedPriceBound432 h p R.nonneg R.weightOne R.weighted

section Whole
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {W W':ActualOldResolvedWick432 N M Read}
variable (H:ActualOldResolvedWickReadAgreement432 W W' agree)
variable (p:ActualOldWickPrimitivePrice432 W)

structure ActualOldWickPrimitiveWeightedReceipts432 where
  plus:ActualOldPrimitiveWeightedReceipt432 H.plus p.Pplus
  J:ActualOldPrimitiveWeightedReceipt432 H.J p.J
  minus:ActualOldPrimitiveWeightedReceipt432 H.minus p.Pminus
  P:ActualOldPrimitiveWeightedReceipt432 H.P p.P
  Pc:ActualOldPrimitiveWeightedReceipt432 H.Pc p.Pc
  M0:ActualOldPrimitiveWeightedReceipt432 H.M0 p.M0
  Mc:ActualOldPrimitiveWeightedReceipt432 H.Mc p.Mc
  Ep:ActualOldPrimitiveWeightedReceipt432 H.Ep p.Ep
  Eh:ActualOldPrimitiveWeightedReceipt432 H.Eh p.Eh

def ActualOldWickPrimitiveWeightedReceipts432.priceOnChart
    (R:ActualOldWickPrimitiveWeightedReceipts432 H p):
    ActualOldWickPriceOnChart432 (W':=W') p:=
  ⟨R.plus.bound,R.J.bound,R.minus.bound,R.P.bound,R.Pc.bound,
    R.M0.bound,R.Mc.bound,R.Ep.bound,R.Eh.bound⟩

/-- Physical open and pair cap on the exact chart-resolved
assignment role, p_next's hoo/hcp. Primitive values on the new
chart may differ from base; only their positive upper receipts
and same structural label transport are used. -/
theorem actualOldWickPrimitiveWeightedReceipts_O_C432
    (R:ActualOldWickPrimitiveWeightedReceipts432 H p)
    (hOpen:∀i j q,R.priceOnChart.openBound.shape i j q=H.physicalOpen.shape i j q)
    (hPair:∀i j q,R.priceOnChart.pairBound.shape i j q=H.physicalPair.shape i j q):
    (∀i j q,‖(actualOldResolvedOpen432 N M W').bank.coef i j
      (H.physicalOpen.shape i j q)‖≤p.wo i j q) ∧
    (∀i j q,‖(actualOldResolvedPair432 N M W').bank.coef i j
      (H.physicalPair.shape i j q)‖≤p.wp i j q):=
  ⟨R.priceOnChart.wo_dominates H hOpen,R.priceOnChart.wp_dominates H hPair⟩

end Whole
end
end Step17Source.Occupied.Marked
