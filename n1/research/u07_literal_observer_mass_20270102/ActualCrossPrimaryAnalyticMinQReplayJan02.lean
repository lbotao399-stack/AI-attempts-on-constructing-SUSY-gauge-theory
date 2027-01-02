import B7ActualOldAnalyticMinQ432
import ActualOldNativeRawFullBondLikelihoodReadLocal432

/-! Local read replay of the ACTUAL analytic minQ worker,
including its total average-zero branch. No substituting
the ordinary sample fallback outside the protected chart.
Use the exact original complete bond raw read donor, which
contains both rooted minima and every connector path. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualNativeSignedPathStokes948
open ActualNativeGroupedPathPrice851 ActualPredictorTrueMean851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)

theorem actualCrossPrimaryAnalyticConnectorJan02(U U':Config n)(e:Link m)
    (hr:∀l∈actualOldNativeRawFullBondReads432 G e,U l=U' l):
    actualOldAnalyticMinConnector432 G U e=actualOldAnalyticMinConnector432 G U' e:=by
  have hL:∀l∈actualOldNativeRawFullSiteReads432 G e.1,U l=U' l:=fun l h=>hr l
    (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hR:∀l∈actualOldNativeRawFullSiteReads432 G (advance e.1 e.2),U l=U' l:=fun l h=>hr l
    (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  funext b
  unfold actualOldAnalyticMinConnector432
  rw [actualOldNativeRawFullRootedMinLocal432 G U U' e.1 hL,
      actualOldNativeRawFullRootedMinLocal432 G U U' (advance e.1 e.2) hR,
      actualTransportReads U U' _ _ (fun l h=>hr l (actualOldNativeRawFullLineMem432 G e b l h))]

theorem actualCrossPrimaryAnalyticMinQJan02(U U':Config n)(e:Link m)
    (hr:∀l∈actualOldNativeRawFullBondReads432 G e,U l=U' l):
    actualOldAnalyticMinQ432 G U e=actualOldAnalyticMinQ432 G U' e:=by
  classical
  have ha:actualOldAnalyticMinAverage432 G U e=actualOldAnalyticMinAverage432 G U' e:=by
    unfold actualOldAnalyticMinAverage432
    rw [actualCrossPrimaryAnalyticConnectorJan02 G U U' e hr]
  unfold actualOldAnalyticMinQ432
  rw [ha]

end
end XuGap.ActualOldReverseRawTaggedPredictor432
