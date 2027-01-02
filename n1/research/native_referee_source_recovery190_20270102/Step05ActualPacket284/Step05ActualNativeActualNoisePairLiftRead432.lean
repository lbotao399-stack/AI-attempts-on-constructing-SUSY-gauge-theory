import Step05ActualNativeCrossPeriodFixedRootModel432
import Step05ActualNativeX0ActualFamily432
import Step05ActualNativeFineCenterLifted432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance noisePairExpandN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance noisePairExpandM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance noisePairExpandDraw:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn:ℝ)
local notation "G[" n "]"=>rawTopNativeX0ExpansionGeom432 step δF δQ Cn n (D n)
def rawTopNativeNoiseLiftStart432 (x:LiftVector)(v:LiftVector):LiftVector:=
  rawTopNativeLiftedPathEnd432 (fun t=>(step.L:ℤ)*x t) (canonicalRoute v)

theorem rawTopNativeActualNoiseSiteLiftRead432(n:ℕ)(x:LiftVector)(i:I):
    (G[n]).site (rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) x) i=
      rawTopNativePeriodizeLiftSite432 (n:=(NF n).val) (rawTopNativeNoiseLiftStart432 step x ((D n).T.lift i)):=by
  change endSigned (fineCenter (n:=(NF n).val) (m:=(MC n).val) step.L step.hL rfl (rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) x))
    (canonicalRoute ((D n).T.lift i))=_
  rw [rawTopNativeFineCenterLifted432 (hNM:=rfl)]
  unfold rawTopNativeNoiseLiftStart432
  rw [rawTopNativePeriodizedPathEnd432]

theorem rawTopNativeActualNoisePairLiftRead432(n m:ℕ)
    (lift:I→LiftVector)(hLift:∀n,(D n).T.lift=lift)
    (A:RawTopPhysicalPotential432 (NF n).val)(B:RawTopPhysicalPotential432 (NF m).val)(x:LiftVector)
    (hRead:∀i j:I,∀o:FrameOrder,∀d∈rawTopNativeLiftedPathDescriptors432
       (rawTopNativeNoiseLiftStart432 step x (lift i)) (actualOrderedLiftRoute o (lift j-lift i)),∀c:Fin 3,
       A (rawTopNativePeriodizeLiftDescriptor432 (n:=(NF n).val) d).1 c=
       B (rawTopNativePeriodizeLiftDescriptor432 (n:=(NF m).val) d).1 c):
    rawPair432 G[n] (rawTopPhysicalRealFrame432 A 1) (rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) x)=
      rawPair432 G[m] (rawTopPhysicalRealFrame432 B 1) (rawTopNativePeriodizeLiftSite432 (n:=(MC m).val) x):=by
  funext i j o
  unfold rawPair432
  rw [rawTopNativeActualNoiseSiteLiftRead432 step D δF δQ Cn n x i,rawTopNativeActualNoiseSiteLiftRead432 step D δF δQ Cn m x i]
  change signedTransport (rawTopPhysicalRealFrame432 A 1) _ (actualOrderedLiftRoute o ((D n).T.lift j-(D n).T.lift i))=
    signedTransport (rawTopPhysicalRealFrame432 B 1) _ (actualOrderedLiftRoute o ((D m).T.lift j-(D m).T.lift i))
  rw [hLift n,hLift m]
  exact rawTopNativeCrossPeriodSignedPhysicalPath432 A B _ _ (hRead i j o)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseSiteLiftRead432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoisePairLiftRead432
