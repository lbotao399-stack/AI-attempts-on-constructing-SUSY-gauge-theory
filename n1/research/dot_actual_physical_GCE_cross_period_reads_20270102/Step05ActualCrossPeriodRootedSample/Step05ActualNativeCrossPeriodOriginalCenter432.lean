import Step05ActualNativeFixedSampleCenter432
import Step05ActualNativeFixedSampleCenterReentry432

/-! Same original center on two actual periodic geometries whenever
each numbered live rooted sample agrees. The center condition is the
literal compact condition at the same fixed radius; no sample
deduplication and no fitted center selection. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompactAngle851
open scoped Matrix BigOperators
variable {n m n' m':ℕ}[NeZero n][NeZero m][NeZero n'][NeZero m']
variable {Patch Order TagA TagB Box Edge Face:Type}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (H:RawPredictorGeometry (n:=n') (m:=m') (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
local notation "D" => Fin JN→Box

theorem rawTopNativeCrossPeriodOriginalCenterCondition432(U:Config n)(V:Config n')
    (y:Site m)(z:Site m')(rad:ℝ)
    (hRead:∀d:D,rawRootedMin432 G U y (rawTopOriginalCenterSample432 G y d)=
      rawRootedMin432 H V z (rawTopOriginalCenterSample432 H z d))(c:SU2):
    rawTopOriginalCenterCondition432 G rad U y c↔rawTopOriginalCenterCondition432 H rad V z c:=by
  unfold rawTopOriginalCenterCondition432
  simp_rw [hRead]

theorem rawTopNativeCrossPeriodOriginalCenter432(U:Config n)(V:Config n')
    (y:Site m)(z:Site m')(rad:ℝ)
    (hRead:∀d:D,rawRootedMin432 G U y (rawTopOriginalCenterSample432 G y d)=
      rawRootedMin432 H V z (rawTopOriginalCenterSample432 H z d))
    (hUnique:∃!c:SU2,rawTopOriginalCenterCondition432 G rad U y c):
    rawTopOriginalCenter432 G rad U y=rawTopOriginalCenter432 H rad V z:=by
  have hEq(c:SU2):rawTopOriginalCenterCondition432 G rad U y c↔rawTopOriginalCenterCondition432 H rad V z c:=
    rawTopNativeCrossPeriodOriginalCenterCondition432 G H U V y z rad hRead c
  have hU:∃!c:SU2,rawTopOriginalCenterCondition432 H rad V z c:=by
    obtain ⟨c,hc,hu⟩:=hUnique
    exact ⟨c,(hEq c).mp hc,fun v hv=>hu v ((hEq v).mpr hv)⟩
  have hG:=rawTopOriginalCenter_spec432 G rad U y hUnique
  have hH:=rawTopOriginalCenter_spec432 H rad V z hU
  exact hUnique.unique hG ((hEq _).mpr hH)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodOriginalCenterCondition432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodOriginalCenter432
