import Step05ActualNativeCrossPeriodBasedBank432

/-! Same actual flat-germ rooted model on two periods. Both local
branches use one fixed finite ambient based minimizer ψ, not distinct
period-dependent choices. Preliminary path is the literal signed word
on the true physical lift. The native Borel reentry is the already
proved original FixedBasedRootedPhysical theorem. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedPathStokes948
open scoped Matrix BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
variable {I:Type}[Fintype I]

def rawTopNativeFixedActualRootModel432 (ψ:ActualOldBasedMatrixBank432 I→FrameVec I)
    (r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(i0 i:I)(A:RawTopPhysicalPotential432 n):SU2:=
  let z:=ψ (rawTopNativeActualBasedBank432 r lift σ A)
  (actualFrameExpGroup (fun c=>z (i0,c)))⁻¹*
    actualFrameExpGroup (fun c=>z (i,c))*
    signedTransport (rawTopPhysicalRealFrame432 A 1) r (actualOrderedLiftRoute σ (lift i))

theorem rawTopNativeCrossPeriodSignedPhysicalPath432(A:RawTopPhysicalPotential432 n)(B:RawTopPhysicalPotential432 m)
    (x:LiftVector)(p:List Step)
    (hRead:∀d∈rawTopNativeLiftedPathDescriptors432 x p,∀c:Fin 3,
      A (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1 c=B (rawTopNativePeriodizeLiftDescriptor432 (n:=m) d).1 c):
    signedTransport (rawTopPhysicalRealFrame432 A 1) (rawTopNativePeriodizeLiftSite432 (n:=n) x) p=
    signedTransport (rawTopPhysicalRealFrame432 B 1) (rawTopNativePeriodizeLiftSite432 (n:=m) x) p:=by
  rw [←rawTopNativePathDescriptorProduct432,←rawTopNativePathDescriptorProduct432,
    ←rawTopNativePeriodizedPathDescriptors432,←rawTopNativePeriodizedPathDescriptors432]
  exact rawTopNativeCrossPeriodDescriptorGroup432 A B _ hRead

theorem rawTopNativeCrossPeriodFixedActualRootModel432(ψ:ActualOldBasedMatrixBank432 I→FrameVec I)
    (A:RawTopPhysicalPotential432 n)(B:RawTopPhysicalPotential432 m)
    (r:LiftVector)(lift:I→LiftVector)(σ:FrameOrder)(i0 i:I)
    (hRead:∀i j:I,∀o:FrameOrder,∀d∈rawTopNativeLiftedBasedPairDescriptors432 r lift σ i j o,∀c:Fin 3,
      A (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1 c=B (rawTopNativePeriodizeLiftDescriptor432 (n:=m) d).1 c)
    (hPrelim:∀d∈rawTopNativeLiftedPathDescriptors432 r (actualOrderedLiftRoute σ (lift i)),∀c:Fin 3,
      A (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1 c=B (rawTopNativePeriodizeLiftDescriptor432 (n:=m) d).1 c):
    rawTopNativeFixedActualRootModel432 ψ (rawTopNativePeriodizeLiftSite432 (n:=n) r) lift σ i0 i A=
    rawTopNativeFixedActualRootModel432 ψ (rawTopNativePeriodizeLiftSite432 (n:=m) r) lift σ i0 i B:=by
  unfold rawTopNativeFixedActualRootModel432
  rw [rawTopNativeCrossPeriodActualBasedBank432 A B r lift σ hRead,
    rawTopNativeCrossPeriodSignedPhysicalPath432 A B r _ hPrelim]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodSignedPhysicalPath432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodFixedActualRootModel432
