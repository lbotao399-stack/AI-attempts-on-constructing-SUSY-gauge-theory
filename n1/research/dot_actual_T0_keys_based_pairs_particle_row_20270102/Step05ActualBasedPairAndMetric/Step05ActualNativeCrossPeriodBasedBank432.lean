import Step05ActualNativeCrossPeriodPhysicalCovCoeff432
import Step05ActualNativeBasedPairDescriptors432
import Step05ActualNativeBasedBankUniformJet432

/-! Exact same fixed finite ambient based pair bank on two periods,
read through literal integer-cover preliminary, pair, and reverse
preliminary descriptors. No branch fits or periodic shortest paths
are substituted; ψ can therefore receive exactly the same input on
two native periods whenever the true local numbered fields agree. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
variable {I:Type}[Fintype I]

def rawTopNativeLiftedBasedPairDescriptors432(r:LiftVector)(lift:I→LiftVector)(σ:FrameOrder)(i j:I)(o:FrameOrder):
    List RawTopNativeLiftedDescriptor432:=
  rawTopNativeLiftedPathDescriptors432 r (actualOrderedLiftRoute σ (lift i))++
  rawTopNativeLiftedPathDescriptors432 (rawTopNativeLiftedPathEnd432 r (actualOrderedLiftRoute σ (lift i))) (actualOrderedLiftRoute o (lift j-lift i))++
  rawTopNativeLiftedPathDescriptors432 (rawTopNativeLiftedPathEnd432 r (actualOrderedLiftRoute σ (lift j))) (reverseGaugeRoute (actualOrderedLiftRoute σ (lift j)))

theorem rawTopNativeLiftedBasedPairPeriodize432(r:LiftVector)(lift:I→LiftVector)(σ:FrameOrder)(i j:I)(o:FrameOrder):
    (rawTopNativeLiftedBasedPairDescriptors432 r lift σ i j o).map (rawTopNativePeriodizeLiftDescriptor432 (n:=n))=
      rawTopNativeBasedPairDescriptors432 (actualOrderedFrameTable (rawTopNativePeriodizeLiftSite432 (n:=n) r) lift σ) i j o:=by
  unfold rawTopNativeLiftedBasedPairDescriptors432 rawTopNativeBasedPairDescriptors432
  simp only [List.map_append,rawTopNativePeriodizedPathDescriptors432,rawTopNativePeriodizedPathEnd432]
  rw [actualOrderedRouteEndpoint (rawTopNativePeriodizeLiftSite432 (n:=n) r) σ (lift i)]
  rfl

theorem rawTopNativeCrossPeriodDescriptorGroup432(A:RawTopPhysicalPotential432 n)(B:RawTopPhysicalPotential432 m)
    (ds:List RawTopNativeLiftedDescriptor432)
    (hRead:∀d∈ds,∀c:Fin 3,A (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1 c=
      B (rawTopNativePeriodizeLiftDescriptor432 (n:=m) d).1 c):
    rawTopNativeDescriptorProduct432 (ds.map (rawTopNativePeriodizeLiftDescriptor432 (n:=n))) A=
      rawTopNativeDescriptorProduct432 (ds.map (rawTopNativePeriodizeLiftDescriptor432 (n:=m))) B:=by
  induction ds with
  | nil=>rfl
  | cons d ds ih=>
    have h: A (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1=B (rawTopNativePeriodizeLiftDescriptor432 (n:=m) d).1:=
      funext (hRead d (by simp))
    have hTail:=ih (fun q hq=>hRead q (by simp [hq]))
    simp only [List.map_cons,rawTopNativeDescriptorProduct432,List.prod_cons]
    change rawTopNativeDescriptorGroup432 (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d) A*
        rawTopNativeDescriptorProduct432 (ds.map (rawTopNativePeriodizeLiftDescriptor432 (n:=n))) A=
      rawTopNativeDescriptorGroup432 (rawTopNativePeriodizeLiftDescriptor432 (n:=m) d) B*
        rawTopNativeDescriptorProduct432 (ds.map (rawTopNativePeriodizeLiftDescriptor432 (n:=m))) B
    rw [hTail]
    congr 1
    unfold rawTopNativeDescriptorGroup432
    change (if d.2 then rawTopPhysicalRealFrame432 A 1 (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1 else
      (rawTopPhysicalRealFrame432 A 1 (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1)⁻¹)=
      (if d.2 then rawTopPhysicalRealFrame432 B 1 (rawTopNativePeriodizeLiftDescriptor432 (n:=m) d).1 else
      (rawTopPhysicalRealFrame432 B 1 (rawTopNativePeriodizeLiftDescriptor432 (n:=m) d).1)⁻¹)
    unfold rawTopPhysicalRealFrame432
    rw [h]

theorem rawTopNativeCrossPeriodActualBasedBank432(A:RawTopPhysicalPotential432 n)(B:RawTopPhysicalPotential432 m)
    (r:LiftVector)(lift:I→LiftVector)(σ:FrameOrder)
    (hRead:∀i j:I,∀o:FrameOrder,∀d∈rawTopNativeLiftedBasedPairDescriptors432 r lift σ i j o,∀c:Fin 3,
      A (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1 c=B (rawTopNativePeriodizeLiftDescriptor432 (n:=m) d).1 c):
    rawTopNativeActualBasedBank432 (rawTopNativePeriodizeLiftSite432 (n:=n) r) lift σ A=
      rawTopNativeActualBasedBank432 (rawTopNativePeriodizeLiftSite432 (n:=m) r) lift σ B:=by
  funext i j o a b
  unfold rawTopNativeActualBasedBank432
  rw [rawTopNativeBasedPairDescriptorRead432,rawTopNativeBasedPairDescriptorRead432,
    ←rawTopNativeLiftedBasedPairPeriodize432,←rawTopNativeLiftedBasedPairPeriodize432]
  rw [rawTopNativeCrossPeriodDescriptorGroup432 A B _ (hRead i j o)]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLiftedBasedPairPeriodize432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodActualBasedBank432
