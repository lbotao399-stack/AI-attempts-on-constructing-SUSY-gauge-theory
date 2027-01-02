import Step05ActualNativeCrossPeriodOriginalCenter432

/-! Local equality of the original centered choice when its actual
complete numbered rooted roster is identical. Both the unique
condition and original conditional definition are exactly the same;
this is a value statement, never a smoothness claim on the fallback. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)

theorem rawTopNativeOriginalCenterReadLocal432(U V:Config n)(y:Site m)(rad:ℝ)
    (hRead:rawRootedMin432 G U y=rawRootedMin432 G V y):
    rawTopOriginalCenter432 G rad U y=rawTopOriginalCenter432 G rad V y:=by
  classical
  have h:rawTopOriginalCenterCondition432 G rad U y=rawTopOriginalCenterCondition432 G rad V y:=by
    funext c
    unfold rawTopOriginalCenterCondition432
    rw [hRead]
  by_cases hu:∃!c:SU2,rawTopOriginalCenterCondition432 G rad U y c
  · exact rawTopNativeCrossPeriodOriginalCenter432 G G U V y y rad
      (fun d=>congrFun hRead (rawTopOriginalCenterSample432 G y d)) hu
  · have hv:¬∃!c:SU2,rawTopOriginalCenterCondition432 G rad V y c:=by
      rw [←h]
      exact hu
    unfold rawTopOriginalCenter432
    rw [dif_neg hu,dif_neg hv]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeOriginalCenterReadLocal432
