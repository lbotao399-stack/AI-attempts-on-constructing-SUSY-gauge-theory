import ActualOldNativeScheduledAlignedPairCore432
import ActualOldOrdinaryOriginalAlignedRepairLinkCore432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeCurvatureChord851
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]

def actualOldNativeAlignedOriginalForest432 (F:ActualOldNativeAuxiliaryForestPaths432 n):
    ActualOldOrdinaryOriginalAuxiliaryForest432 n:=
  ⟨F.root,F.route,F.endpoint,F.rootPath,F.bound,F.length_bound⟩

theorem actualOldNativeAlignedReferenceCap432 (L:ℕ)(Ustar:Config m)(V Vs:Config n)
    (F:ActualOldNativeAuxiliaryForestPaths432 n)(d:ℝ)(hd:0≤d)(χ:ℝ→ℝ)
    (hχ:∀s,0≤χ s∧χ s≤1)(e:Link n):
    actualOldNativeRelativeChord432
      (actualOldNativeAlignedCompatibleFine432 L Ustar V Vs F d χ e)
      (repairedFine L Ustar V (actualOldNativeAuxiliaryUndoFrame432 V F) d χ e)≤4*d:=
  actualOldOrdinaryOriginalAlignedLinkCap432 L Ustar V Vs (actualOldNativeAlignedOriginalForest432 F) d hd χ hχ e
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAlignedReferenceCap432
