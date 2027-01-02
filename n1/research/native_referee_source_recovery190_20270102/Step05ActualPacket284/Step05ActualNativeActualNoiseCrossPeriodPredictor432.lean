import Step05ActualNativeActualNoiseCrossPeriodLocal432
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
local instance noisePredN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance noisePredM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance noisePredDraw:Nonempty (Fin 4 → Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn:ℝ)
local notation "G[" n "]"=>rawTopNativeX0ExpansionGeom432 step δF δQ Cn n (D n)
variable (a:∀n:ℕ,Site (MC n).val → TagA)(b:∀n:ℕ,Link (MC n).val → TagB)(hδQ:δQ≤1)
theorem rawTopNativeActualNoiseCrossPeriodPredictor432(n m:ℕ)
    (lift:I → LiftVector)(hLift:∀n,(D n).T.lift=lift)(hInj:Function.Injective lift)
    (A:RawTopPhysicalPotential432 (NF n).val)(B:RawTopPhysicalPotential432 (NF m).val)(x:LiftVector)(j:Fin 4)(rad:ℝ)
    (hMemN:∀e:Link (MC n).val,∀d:Fin step.J → Fin 4 → Fin step.L,(D n).mD e ((D n).dD e d)=(D n).T.member d)
    (hMemM:∀e:Link (MC m).val,∀d:Fin step.J → Fin 4 → Fin step.L,(D m).mD e ((D m).dD e d)=(D m).T.member d)
    (hRead:∀e:Bool,∀i l:I,∀o:FrameOrder,∀d∈rawTopNativeLiftedPathDescriptors432
         (rawTopNativeNoiseLiftStart432 step (if e then rawTopNativeLiftedStepEnd432 x (.inl j) else x) (lift i))
         (actualOrderedLiftRoute o (lift l-lift i)),∀c:Fin 3,
       A (rawTopNativePeriodizeLiftDescriptor432 (n:=(NF n).val) d).1 c=
       B (rawTopNativePeriodizeLiftDescriptor432 (n:=(NF m).val) d).1 c)
    (hLine:∀i:I,∀d∈rawTopNativeLiftedPathDescriptors432 (rawTopNativeNoiseLiftStart432 step x (lift i)) (List.replicate step.L (.inl j)),∀c:Fin 3,
       A (rawTopNativePeriodizeLiftDescriptor432 (n:=(NF n).val) d).1 c=
       B (rawTopNativePeriodizeLiftDescriptor432 (n:=(NF m).val) d).1 c):
    let e:Link (MC n).val:=(rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) x,j)
    let e':Link (MC m).val:=(rawTopNativePeriodizeLiftSite432 (n:=(MC m).val) x,j)
    let U:=rawTopPhysicalRealFrame432 A 1
    let V:=rawTopPhysicalRealFrame432 B 1
    rawSiteOK432 G[n] U e.1 → rawSiteOK432 G[n] U (advance e.1 j) → 
    rawSiteOK432 G[m] V e'.1 → rawSiteOK432 G[m] V (advance e'.1 j) → rawBondOK432 G[n] U (a n) e → 
    rawTopOriginalCenter432 G[n] rad U e.1=rawTopOriginalCenter432 G[m] rad V e'.1∧
    rawTopOriginalCenter432 G[n] rad U (advance e.1 j)=rawTopOriginalCenter432 G[m] rad V (advance e'.1 j)∧
    rawPredictor432 G[n] U (a n) (b n) hδQ e=rawPredictor432 G[m] V (a m) (b m) hδQ e':=by
  intro e e' U V hNL hNR hML hMR hBond
  let z:=rawTopNativeLiftedStepEnd432 x (.inl j)
  have hL:=rawTopNativeActualNoiseCrossPeriodRootAndCenter432 step D δF δQ Cn n m lift hLift hInj A B x rad hMemN hMemM
     (by simpa using hRead false)
  have hR:=rawTopNativeActualNoiseCrossPeriodRootAndCenter432 step D δF δQ Cn n m lift hLift hInj A B z rad hMemN hMemM
     (by simpa [z] using hRead true)
  have hNextN:rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) z=advance e.1 j:=
    rawTopNativePeriodizedStepEnd432 x (.inl j)
  have hNextM:rawTopNativePeriodizeLiftSite432 (n:=(MC m).val) z=advance e'.1 j:=
    rawTopNativePeriodizedStepEnd432 x (.inl j)
  rw [hNextN,hNextM] at hR
  have hConn(d:Fin step.J → Fin 4 → Fin step.L):
      rawConnector432 G[n] U (a n) e ((G[n]).decode e d)=rawConnector432 G[m] V (a m) e' ((G[m]).decode e' d):=by
    have hMember:(D n).T.member d=(D m).T.member d:=by
      apply hInj
      rw [←hLift n,(D n).T.memberLift,hLift n,←hLift m,(D m).T.memberLift]
    have hNR':rawSiteOK432 G[n] U (advance e.1 e.2):=hNR
    have hMR':rawSiteOK432 G[m] V (advance e'.1 e'.2):=hMR
    unfold rawConnector432
    simp only [rawSelectedFrame432,hNL,hNR',hML,hMR',if_true]
    change rawRootedMin432 G[n] U e.1 ((D n).mD e ((D n).dD e d))*
      signedTransport U ((G[n]).site e.1 ((D n).mD e ((D n).dD e d))) (List.replicate step.L (.inl j)) *
      (rawRootedMin432 G[n] U (advance e.1 j) ((D n).mD e ((D n).dD e d)))⁻¹ =
      rawRootedMin432 G[m] V e'.1 ((D m).mD e' ((D m).dD e' d))*
      signedTransport V ((G[m]).site e'.1 ((D m).mD e' ((D m).dD e' d))) (List.replicate step.L (.inl j)) *
      (rawRootedMin432 G[m] V (advance e'.1 j) ((D m).mD e' ((D m).dD e' d)))⁻¹
    rw [hMemN,hMemM,hMember,hL.1,hR.1]
    rw [rawTopNativeActualNoiseSiteLiftRead432 step D δF δQ Cn n x ((D m).T.member d),
        rawTopNativeActualNoiseSiteLiftRead432 step D δF δQ Cn m x ((D m).T.member d)]
    have hh:=rawTopNativeCrossPeriodSignedPhysicalPath432 A B
      (rawTopNativeNoiseLiftStart432 step x (lift ((D m).T.member d))) (List.replicate step.L (.inl j)) (hLine ((D m).T.member d))
    have hStartN:rawTopNativeNoiseLiftStart432 step x ((D n).T.lift ((D m).T.member d))=
        rawTopNativeNoiseLiftStart432 step x (lift ((D m).T.member d)):=
      congrArg (rawTopNativeNoiseLiftStart432 step x) (congrFun (hLift n) _)
    have hStartM:rawTopNativeNoiseLiftStart432 step x ((D m).T.lift ((D m).T.member d))=
        rawTopNativeNoiseLiftStart432 step x (lift ((D m).T.member d)):=
      congrArg (rawTopNativeNoiseLiftStart432 step x) (congrFun (hLift m) _)
    rw [hStartN,hStartM,hh]
  have hPred:=rawTopNativeCrossPeriodDecodedPredictor432 G[n] G[m] U V (a n) (a m) (b n) (b m) e e' hδQ hδQ rfl hBond hConn
  exact ⟨hL.2,hR.2,hPred.2.2⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseCrossPeriodPredictor432
