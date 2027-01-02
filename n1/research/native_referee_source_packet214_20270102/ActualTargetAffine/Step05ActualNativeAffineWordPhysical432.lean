import Step05ActualNativeAffineLiftedAxis432

/-! Physical finite-period reentry on the true stored lifted path.
Only the actual descriptor occurrences need agree with the affine source. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeAdditiveAxialCurl851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualLiftedAffinePhysicalWord432
    (a:Cochain n)(b:Fin 4→Fin 4→ℝ)(c:ℝ)(x:LiftVector)(p:List Step)
    (hRead:∀d∈rawTopNativeLiftedPathDescriptors432 x p,
      a ((rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1)=firstLiftedAffine432 b c d.1.1 d.1.2):
    sumSigned a (rawTopNativePeriodizeLiftSite432 (n:=n) x) p=
      actualLiftedAffineWord432 b c x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    have hHd:=hRead (rawTopNativeLiftedStepDescriptor432 x s) (by simp [rawTopNativeLiftedPathDescriptors432])
    have hTl:∀d∈rawTopNativeLiftedPathDescriptors432 (rawTopNativeLiftedStepEnd432 x s) p,
      a (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1=firstLiftedAffine432 b c d.1.1 d.1.2:=by
      intro d hd;exact hRead d (by simp [rawTopNativeLiftedPathDescriptors432,hd])
    change stepVal a (rawTopNativePeriodizeLiftSite432 (n:=n) x) s+
      sumSigned a (stepEnd (rawTopNativePeriodizeLiftSite432 (n:=n) x) s) p=
      actualLiftedAffineRead432 b c (rawTopNativeLiftedStepDescriptor432 x s)+
        actualLiftedAffineWord432 b c (rawTopNativeLiftedStepEnd432 x s) p
    rw [←rawTopNativePeriodizedStepEnd432,ih _ hTl]
    congr 1
    cases s with
    | inl j =>
      simpa [stepVal,actualLiftedAffineRead432,rawTopNativeLiftedStepDescriptor432,
        rawTopNativePeriodizeLiftDescriptor432] using hHd
    | inr j =>
      have h:=congrArg Neg.neg hHd
      simpa [stepVal,actualLiftedAffineRead432,rawTopNativeLiftedStepDescriptor432,
        rawTopNativePeriodizeLiftDescriptor432,rawTopNativePeriodizedStepEnd432,stepEnd] using h

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualLiftedAffinePhysicalWord432
