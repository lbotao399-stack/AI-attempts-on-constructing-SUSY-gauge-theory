import ActualOldNativeRawGoodBondReadRoster432
import ActualOldNativeRawSuccessfulBondReadLocal432
/-! Complete physical read roster of the actual original successful
branch: both pair and root test arrays and all TagB sampled straight
lines. Duplicate links removed only in the support set, not products.
This includes the original successful branch tests, not axial fallback. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativeGroupedPathPrice851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)

/-- One actual successful raw branch and equality on its complete
physical deciding/value reads suffice for the other field, including
the exact normalized predictor value. No implication for fallback. -/
theorem actualOldNativeRawSuccessfulBondCompleteReadLocal432(U V:Config n)(a:Site m→TagA)
    (b:Link m→TagB)(hδ:G.δQ≤1)(e:Link m)
    (hU:rawSiteOK432 G U e.1∧rawSiteOK432 G U (advance e.1 e.2)∧rawBondOK432 G U a e)
    (hread:∀l∈actualOldNativeRawGoodBondReads432 G e,U l=V l):
    rawPredictor432 G U a b hδ e=rawPredictor432 G V a b hδ e:=by
  have hV:=actualOldNativeRawGoodBondTestReadLocal432 G U V a e hread hU
  exact actualOldNativeRawSuccessfulBondReadLocal432 G U V a b hδ e
    hU.1 hU.2.1 hV.1 hV.2.1 hU.2.2 hV.2.2
    (fun y hy i j o l h=>hread l (actualOldNativeRawGoodBondPairReads432 G e y hy i j o l h))
    (fun j l h=>hread l (actualOldNativeRawGoodBondLineReads432 G e j l h))
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawSuccessfulBondCompleteReadLocal432
