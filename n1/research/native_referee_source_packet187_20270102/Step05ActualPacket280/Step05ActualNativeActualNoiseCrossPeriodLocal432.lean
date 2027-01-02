import Step05ActualNativeActualNoisePairLiftRead432
import Step05ActualNativeCrossPeriodDecodedPredictor432
import Step05ActualNativeCrossPeriodTableMember432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance noiseLocalN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance noiseLocalM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance noiseLocalDraw:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn:ℝ)
local notation "G[" n "]"=>rawTopNativeX0ExpansionGeom432 step δF δQ Cn n (D n)
theorem rawTopNativeActualNoiseCrossPeriodRootAndCenter432(n m:ℕ)
    (lift:I→LiftVector)(hLift:∀n,(D n).T.lift=lift)(hInj:Function.Injective lift)
    (A:RawTopPhysicalPotential432 (NF n).val)(B:RawTopPhysicalPotential432 (NF m).val)(x:LiftVector)(rad:ℝ)
    (hMemN:∀e:Link (MC n).val,∀d:Fin step.J→Fin 4→Fin step.L,(D n).mD e ((D n).dD e d)=(D n).T.member d)
    (hMemM:∀e:Link (MC m).val,∀d:Fin step.J→Fin 4→Fin step.L,(D m).mD e ((D m).dD e d)=(D m).T.member d)
    (hRead:∀i j:I,∀o:FrameOrder,∀d∈rawTopNativeLiftedPathDescriptors432
       (rawTopNativeNoiseLiftStart432 step x (lift i)) (actualOrderedLiftRoute o (lift j-lift i)),∀c:Fin 3,
       A (rawTopNativePeriodizeLiftDescriptor432 (n:=(NF n).val) d).1 c=
       B (rawTopNativePeriodizeLiftDescriptor432 (n:=(NF m).val) d).1 c):
    let y:=rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) x
    let z:=rawTopNativePeriodizeLiftSite432 (n:=(MC m).val) x
    let U:=rawTopPhysicalRealFrame432 A 1
    let V:=rawTopPhysicalRealFrame432 B 1
    rawRootedMin432 G[n] U y=rawRootedMin432 G[m] V z∧
      rawTopOriginalCenter432 G[n] rad U y=rawTopOriginalCenter432 G[m] rad V z:=by
  intro y z U V
  have hr:(G[n]).root y=(G[m]).root z:=by
    change (D n).T.r0=(D m).T.r0
    apply hInj
    have hn:lift (D n).T.r0=0:=by rw [←hLift n,(D n).T.rootLift]
    have hm:lift (D m).T.r0=0:=by rw [←hLift m,(D m).T.rootLift]
    exact hn.trans hm.symm
  have hp:=rawTopNativeActualNoisePairLiftRead432 step D δF δQ Cn n m lift hLift A B x hRead
  have hRoot:=rawTopNativeCrossPeriodChosenRoot432 G[n] G[m] U V y z hr hp
  have hSample:∀d:Fin step.J→Fin 4→Fin step.L,rawTopOriginalCenterSample432 G[n] y d=rawTopOriginalCenterSample432 G[m] z d:=by
    intro d
    change (D n).mD (y,0) ((D n).dD (y,0) d)=(D m).mD (z,0) ((D m).dD (z,0) d)
    rw [hMemN,hMemM]
    apply hInj
    have hn:lift ((D n).T.member d)=actualFirstVariableOffset step.L step.J d:=by rw [←hLift n,(D n).T.memberLift]
    have hm:lift ((D m).T.member d)=actualFirstVariableOffset step.L step.J d:=by rw [←hLift m,(D m).T.memberLift]
    exact hn.trans hm.symm
  exact ⟨hRoot,rawTopNativeCrossPeriodChosenCenter432 G[n] G[m] U V y z rad hRoot hSample⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseCrossPeriodRootAndCenter432
