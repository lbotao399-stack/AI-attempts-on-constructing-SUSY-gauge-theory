import ActualOldNativeRawTaggedPredictorCore432
import OriginalActualNativeGroupedPathPrice851
/-! Exact physical original successful raw Q branch reads only the
actual endpoint pair transport arrays and actual sampled straight
lines. Rooted minimizer choice is literally a function of the same
pair array, not arbitrary Borel field dependence. No fallback branch
or assumption that arbitrary complete logs themselves are local. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
set_option maxHeartbeats 1200000
open XuGap.ActualFrameRowMinimizer851
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativeGroupedPathPrice851 ActualPredictorTrueMean851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)

theorem actualOldNativeRootedMinChoiceCongr432(P Q:Patch→Patch→Order→SU2)
    (r:Patch)(h:P=Q):
    Classical.choose (actualRootedMinimumExists P (actualOldUniformReference432 Order) r)=
      Classical.choose (actualRootedMinimumExists Q (actualOldUniformReference432 Order) r):=by
  subst Q
  rfl

theorem actualOldNativeRawRootedMinimumReadLocal432(U V:Config n)(y:Site m)
    (hp:∀i j o,∀l∈actualRouteReads (G.site y i) (G.pairPath y i j o), U l=V l):
    rawRootedMin432 G U y=rawRootedMin432 G V y:=by
  have he:rawPair432 G U y=rawPair432 G V y:=by
    funext i j o
    exact actualTransportReads U V _ _ (hp i j o)
  change Classical.choose (actualRootedMinimumExists (rawPair432 G U y) (actualOldUniformReference432 Order) (G.root y))=
    Classical.choose (actualRootedMinimumExists (rawPair432 G V y) (actualOldUniformReference432 Order) (G.root y))
  exact actualOldNativeRootedMinChoiceCongr432 _ _ _ he
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRootedMinChoiceCongr432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawRootedMinimumReadLocal432
