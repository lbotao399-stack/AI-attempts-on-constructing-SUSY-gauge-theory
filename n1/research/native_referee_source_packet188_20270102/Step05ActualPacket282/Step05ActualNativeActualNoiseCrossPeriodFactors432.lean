import Step05ActualNativeActualNoiseCrossPeriodPredictor432
import Step05ActualNativeActualNoiseBondTracePrice432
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
local instance noiseFactorsN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance noiseFactorsM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance noiseFactorsDraw:Nonempty (Fin 4 → Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
local notation "G[" n "]"=>rawTopNativeX0ExpansionGeom432 step δF δQ Cn n (D n)
variable (a:∀n:ℕ,Site (MC n).val → TagA)(b:∀n:ℕ,Link (MC n).val → TagB)(hδQ:δQ≤1)
def rawTopNativeActualNoiseExpansionFactors432(n:ℕ)(x:LiftVector)(j:Fin 4)
    (p:RawTopActualJointAllInput432 (NF n) (MC n)):RawTopNativeJointNoiseFactors432:=
  rawTopNativeActualNoiseBondFactors432 (hNM:=rfl) (D n).T (D n).aD (D n).mD (D n).dD
    δF δQ Cn rad (a n) (b n) hδQ (rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) x,j) p

theorem rawTopNativeActualNoiseExpansionFactorsRead432(n m:ℕ)
    (lift:I → LiftVector)(hLift:∀n,(D n).T.lift=lift)(hInj:Function.Injective lift)
    (p:RawTopActualJointAllInput432 (NF n) (MC n))(q:RawTopActualJointAllInput432 (NF m) (MC m))
    (x:LiftVector)(j:Fin 4)
    (hMemN:∀e:Link (MC n).val,∀d:Fin step.J → Fin 4 → Fin step.L,(D n).mD e ((D n).dD e d)=(D n).T.member d)
    (hMemM:∀e:Link (MC m).val,∀d:Fin step.J → Fin 4 → Fin step.L,(D m).mD e ((D m).dD e d)=(D m).T.member d)
    (hRead:∀e:Bool,∀i l:I,∀o:FrameOrder,∀d∈rawTopNativeLiftedPathDescriptors432
         (rawTopNativeNoiseLiftStart432 step (if e then rawTopNativeLiftedStepEnd432 x (.inl j) else x) (lift i))
         (actualOrderedLiftRoute o (lift l-lift i)),∀c:Fin 3,
       p.1 ((rawTopNativePeriodizeLiftDescriptor432 (n:=(NF n).val) d).1,c)=
       q.1 ((rawTopNativePeriodizeLiftDescriptor432 (n:=(NF m).val) d).1,c))
    (hLine:∀i:I,∀d∈rawTopNativeLiftedPathDescriptors432 (rawTopNativeNoiseLiftStart432 step x (lift i)) (List.replicate step.L (.inl j)),∀c:Fin 3,
       p.1 ((rawTopNativePeriodizeLiftDescriptor432 (n:=(NF n).val) d).1,c)=
       q.1 ((rawTopNativePeriodizeLiftDescriptor432 (n:=(NF m).val) d).1,c))
    (hFrame:∀e:Bool,∀c:Fin 3,p.2.1 (rawTopNativePeriodizeLiftSite432 (n:=(MC n).val)
      (if e then rawTopNativeLiftedStepEnd432 x (.inl j) else x),c)=
       q.2.1 (rawTopNativePeriodizeLiftSite432 (n:=(MC m).val) (if e then rawTopNativeLiftedStepEnd432 x (.inl j) else x),c))
    (hStrike:∀c:Fin 3,p.2.2 ((rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) x,j),c)=
       q.2.2 ((rawTopNativePeriodizeLiftSite432 (n:=(MC m).val) x,j),c)):
    let e:Link (MC n).val:=(rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) x,j)
    let e':Link (MC m).val:=(rawTopNativePeriodizeLiftSite432 (n:=(MC m).val) x,j)
    let U:=actualOldPhysicalInsertedField432 (fun (_:Link (NF n).val)=>(1:SU2)) p.1
    let V:=actualOldPhysicalInsertedField432 (fun (_:Link (NF m).val)=>(1:SU2)) q.1
    rawSiteOK432 G[n] U e.1 → rawSiteOK432 G[n] U (advance e.1 j) → 
    rawSiteOK432 G[m] V e'.1 → rawSiteOK432 G[m] V (advance e'.1 j) → rawBondOK432 G[n] U (a n) e → 
    rawTopNativeActualNoiseExpansionFactors432 step D δF δQ Cn rad a b hδQ n x j p=
      rawTopNativeActualNoiseExpansionFactors432 step D δF δQ Cn rad a b hδQ m x j q:=by
  intro e e' U V hNL hNR hML hMR hBond
  let A:=fun l c=>p.1 (l,c)
  let B:=fun l c=>q.1 (l,c)
  have hU:rawTopPhysicalRealFrame432 A 1=U:=by
    funext l
    simp [rawTopPhysicalRealFrame432,U,actualOldPhysicalInsertedField432,A]
  have hV:rawTopPhysicalRealFrame432 B 1=V:=by
    funext l
    simp [rawTopPhysicalRealFrame432,V,actualOldPhysicalInsertedField432,B]
  have hh:=rawTopNativeActualNoiseCrossPeriodPredictor432 step D δF δQ Cn a b hδQ n m lift hLift hInj A B x j rad hMemN hMemM hRead hLine
  dsimp only at hh
  rw [hU,hV] at hh
  obtain ⟨hC1,hC2,hQ⟩:=hh hNL hNR hML hMR hBond
  have hF1:(fun c=>p.2.1 (e.1,c))=(fun c=>q.2.1 (e'.1,c)):=by funext c;exact hFrame false c
  have hF2:(fun c=>p.2.1 (advance e.1 j,c))=(fun c=>q.2.1 (advance e'.1 j,c)):=by
    funext c
    have hF:=hFrame true c
    simpa only [if_true,rawTopNativePeriodizedStepEnd432,stepEnd] using hF
  have hS:(fun c=>p.2.2 (e,c))=(fun c=>q.2.2 (e',c)):=funext hStrike
  change ![fundamental (actualFrameExpGroup (fun c=>p.2.2 (e,c))),
    fundamental (actualFrameExpGroup (fun c=>p.2.1 (advance e.1 j,c))),
    fundamental (rawTopOriginalCenter432 G[n] rad U (advance e.1 j)),
    fundamental (rawPredictor432 G[n] U (a n) (b n) hδQ e)⁻¹,
    fundamental (rawTopOriginalCenter432 G[n] rad U e.1)⁻¹,
    fundamental (actualFrameExpGroup (fun c=>p.2.1 (e.1,c)))⁻¹]=
    ![fundamental (actualFrameExpGroup (fun c=>q.2.2 (e',c))),
    fundamental (actualFrameExpGroup (fun c=>q.2.1 (advance e'.1 j,c))),
    fundamental (rawTopOriginalCenter432 G[m] rad V (advance e'.1 j)),
    fundamental (rawPredictor432 G[m] V (a m) (b m) hδQ e')⁻¹,
    fundamental (rawTopOriginalCenter432 G[m] rad V e'.1)⁻¹,
    fundamental (actualFrameExpGroup (fun c=>q.2.1 (e'.1,c)))⁻¹]
  rw [hS,hF1,hF2,hC1,hC2,hQ]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseExpansionFactorsRead432
