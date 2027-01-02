import Step05ActualNativeCrossPeriodOriginalCenter432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameRowMinimizer851
open scoped BigOperators
variable {n m n' m':ℕ}[NeZero n][NeZero m][NeZero n'][NeZero m']
variable {Patch Order TagA TagB Box Edge Face Edge' Face':Type}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face][Fintype Edge'][Fintype Face']
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (H:RawPredictorGeometry (n:=n') (m:=m') (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge') (Face:=Face') JN)
theorem rawTopNativeCrossPeriodChosenRoot432(U:Config n)(V:Config n')(y:Site m)(z:Site m')
    (hRoot:G.root y=H.root z)(hPair:rawPair432 G U y=rawPair432 H V z):
    rawRootedMin432 G U y=rawRootedMin432 H V z:=by
  let C:=fun (P:Patch→Patch→Order→SU2)(i:Patch)=>Classical.choose (actualRootedMinimumExists P (actualOldUniformReference432 Order) i)
  exact congrArg₂ C hPair hRoot
theorem rawTopNativeCrossPeriodChosenCenter432(U:Config n)(V:Config n')(y:Site m)(z:Site m')(rad:ℝ)
    (hRoot:rawRootedMin432 G U y=rawRootedMin432 H V z)
    (hSample:∀d:Fin JN→Box,rawTopOriginalCenterSample432 G y d=rawTopOriginalCenterSample432 H z d):
    rawTopOriginalCenter432 G rad U y=rawTopOriginalCenter432 H rad V z:=by
  classical
  have hCond:rawTopOriginalCenterCondition432 G rad U y=rawTopOriginalCenterCondition432 H rad V z:=by
    funext c
    unfold rawTopOriginalCenterCondition432
    simp_rw [hRoot,hSample]
  let C:=fun P:SU2→Prop=>if h:∃! c:SU2,P c then Classical.choose h.exists else 1
  exact congrArg C hCond
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodChosenRoot432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodChosenCenter432
