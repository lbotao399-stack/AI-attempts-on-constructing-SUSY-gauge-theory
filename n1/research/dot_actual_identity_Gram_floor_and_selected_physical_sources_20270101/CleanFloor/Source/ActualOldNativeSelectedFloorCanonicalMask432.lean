import ActualOldNativeSelectedFloorUniformPhysical432
import ActualOldNativeAuxForestMaskUnified432

/-! The selected floor uses the same physical native forest as the
actual installed raw held law: exact route/root definitions, not a
new forest, proxy physical period, or numerical support test. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOldNativePhysicalForestMaskCanonical432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(tag:Site m→FrameOrder):
    actualOldPhysicalForestMask432 L hL hn tag=actualOldNativeRawLocalTreeMask432 L hL hn tag:=by
  rfl
theorem actualOldNativePhysicalForestInstalledCanonical432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(tag:Site m→FrameOrder):
    actualOldOrdinaryForestTreeMask432 (actualOldNativeAuxiliaryForest432 L hL hn tag)=
      actualOldPhysicalForestMask432 L hL hn tag:=by
  rw [actualOldNativePhysicalForestMaskCanonical432,actualOldNativeAuxForestMaskSameRoot432]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalForestMaskCanonical432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalForestInstalledCanonical432
