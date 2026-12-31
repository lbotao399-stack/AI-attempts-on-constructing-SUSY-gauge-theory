import ActualOldReverseRawTaggedPredictor432
import Step05ActualFirstHeldMeasuredDeterminant432

/-! At an actual protected copied patch the literal selected raw
frame equals its actual measured unique rooted global minimizer;
not an arbitrary stationary point. Genuine original §8.7 global
minimum identification is an explicit physical prerequisite. -/
noncomputable section
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualFrameRowMinimizer851
  ActualPredictorTrueMean851
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)

theorem actualFirstRawProtectedMinIdentity432 (U:Config n)(y:Site m)
    (a:Site m→TagA)(FT:Patch→SU2)
    (hok:rawSiteOK432 G U y)
    (hUnique:∀h:Patch→SU2,h (G.root y)=1→
      (∀g:Patch→SU2,totalCost (rawPair432 G U y) (actualOldUniformReference432 Order) h
        ≤ totalCost (rawPair432 G U y) (actualOldUniformReference432 Order) g)→h=FT):
    rawSelectedFrame432 G U a y=FT := by
  funext i
  unfold rawSelectedFrame432
  rw [if_pos hok]
  exact congrFun (hUnique _ (rawRootedMinRoot432 G U y)
    (rawRootedMinCost432 G U y)) i

end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualFirstRawProtectedMinIdentity432
