import ActualOldNativeC3ScheduledPositive432
import ActualOldUniformRowChoiceProducer432
/-! Actual complete scheduled C3 row is the same numerical adjacent
fine-root choice used by original all-channel covariance. No replacement
row constants or covariance-measured fit. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
theorem actualOldNativeC3ScheduledRowChoice432(J K:ℕ)(κmin D:ℝ)(hmin:0<κmin):
    ActualOldHistUniformRowChoice432 J κmin (actualOldNativeC3CompleteScheduledRow432 J K κmin D):=
  actualOldHistAdjacentRowFineChoice432 J K κmin
    (actualOldNativeC3StageSigma432 J κmin D)
    (actualOldNativeC3StageSigma432 K κmin D)
    (actualOldNativeC3ScheduledGamma432 J K κmin D)
    (actualOldNativeC3ScheduledRootBounds432 J K κmin D) hmin
    (actualOldNativeC3StageSigmaPositive432 J κmin D).le

theorem actualOldNativeC3ScheduledFineCdPositive432(J K:ℕ)(κmin D:ℝ)(hmin:0<κmin):
    0<(actualOldNativeC3CompleteScheduledRow432 J K κmin D).cdfine:=
  (actualOldNativeC3ScheduledRowChoice432 J K κmin D hmin).cdPos
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3ScheduledRowChoice432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3ScheduledFineCdPositive432
