import ActualOriginalMeasuredVariableGraphJan02
import ActualCorrectedSymmetricWickJan02

/-! Actual chosen old symmetric generator, with Fsigma and X distinct.
Native replay pending; the specialized first bare sign is not replaced. -/
noncomputable section
namespace Step17Source.Occupied.OriginalMeasuredSymmetricGraphJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.OriginalMaskedVariableWickJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.OriginalOneSitePrimitiveBridgeJan02
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
open Step17Source.Occupied.OriginalMeasuredVariableGraphJan02
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualCommonTreeGauge851
open XuGap.ActualOriginalMaskFrozenCommonFineJan02
variable {N M:ℕ+}{Read Key I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
def ordinaryMaskedSymmetricBank (step:ActualOrdinaryHistoryStep)(hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
    (U V:Config N.val)(W:Config M.val)(assigned:Finset (Link N.val))
    (F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
    (raw repaired assignment colRead incomingRead:Link N.val→List Read)
    (coarse:Link M.val→List Read)
    (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):
    OneSiteStepBank N M Read :=
  let F0 := centeredFineOfOriginal N step.L cutF (maskFrozenFine step.L W U V assigned F d0 χ)
  let X := centeredFineOfOriginal N step.L cutF (rawColumn step.L W U F d0 χ)
  let V1 := centeredFineOfOriginal N step.L cutF V
  let U0 := centeredCoarseOfOriginal M cutC W
  let f := actualCenteredFineCut N step.L cutF
  let c := actualCenteredCoarseCut M cutC
  let rF := fineReadOfOriginal N step.L cutF
    (correctedFineRead N M step.L assigned F raw repaired assignment coarse)
  let rX := fineReadOfOriginal N step.L cutF colRead
  let rV := fineReadOfOriginal N step.L cutF incomingRead
  let rC := coarseReadOfOriginal M cutC coarse
  ⟨actualCorrectedSymSharpWickExplicitJan02 hs s X F0 U0 f c η K a rX rF rC Gin V1 rV z,
   actualCorrectedSymGraphExplicitJan02 hs s X F0 U0 f c η K a rX rF rC Gin Gout z,
   actualCorrectedSymContourExplicitJan02 hs s X F0 U0 f c η K a rX rF rC Gin z⟩

def ordinaryMaskedSymmetricTrialFlatContour (step:ActualOrdinaryHistoryStep)
    (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)(assigned:Finset (Link N.val))
    (F:CommonForest N.val)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
    (raw repaired assignment colRead:Link N.val→List Read)(coarse:Link M.val→List Read)
    (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)(z:ℂ):
    ActualRootContourPathFamily (SpinCompression N M) Read :=
  actualCorrectedSymContourExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
    (actualCenteredFineCut N step.L cutF) (actualCenteredCoarseCut M cutC) η K a
    (fineReadOfOriginal N step.L cutF colRead)
    (fineReadOfOriginal N step.L cutF
      (correctedFineRead N M step.L assigned F raw repaired assignment coarse)) (coarseReadOfOriginal M cutC coarse)
    (Gin.scale 0) z

def ordinaryMaskedSymmetricTrialFlatShape (step:ActualOrdinaryHistoryStep)(hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
    (U V:Config N.val)(W:Config M.val)(assigned:Finset (Link N.val))
    (F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
    (raw repaired assignment colRead incomingRead:Link N.val→List Read)
    (coarse:Link M.val→List Read)
    (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):
    ∀i,((ordinaryMaskedSymmetricBank N M step hs s U V W assigned F d0 χ cutF cutC η K a raw repaired assignment colRead incomingRead coarse Gin Gout z).contour.bank 0).Path i i≃((ordinaryMaskedSymmetricTrialFlatContour N M step hs s assigned F cutF cutC η K a raw repaired assignment colRead coarse Gin z).bank 0).Path i i :=
  let F0 := centeredFineOfOriginal N step.L cutF (maskFrozenFine step.L W U V assigned F d0 χ)
  let X := centeredFineOfOriginal N step.L cutF (rawColumn step.L W U F d0 χ)
  let V1 := centeredFineOfOriginal N step.L cutF V
  let U0 := centeredCoarseOfOriginal M cutC W
  let f := actualCenteredFineCut N step.L cutF
  let c := actualCenteredCoarseCut M cutC
  let rF := fineReadOfOriginal N step.L cutF
    (correctedFineRead N M step.L assigned F raw repaired assignment coarse)
  let rX := fineReadOfOriginal N step.L cutF colRead
  let rV := fineReadOfOriginal N step.L cutF incomingRead
  let rC := coarseReadOfOriginal M cutC coarse
  fun i=>(actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X (fun _=>1) F0 (fun _=>1) U0 (fun _=>1) f c η K a rX rX rF rF rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z z 0 0).shape i i

variable (T:ActualOldMeasuredStationaryState N M Read Key I)
local notation "C" => T.template.common
def actualMeasuredSymmetricMaskedBank
    (U V:Config N.val)(W:Config M.val)(assigned:Finset (Link N.val))
    (F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
    (raw repaired assignment colRead incomingRead:Link N.val→List Read)
    (coarse:Link M.val→List Read)(z:ℂ):
    OneSiteStepBank N M Read :=
  let Gin:=priorActualMeasuredStationary T
    (maskFrozenFine C.gaugeStep.L W U V assigned F d0 χ)
    (correctedFineRead N M C.gaugeStep.L assigned F raw repaired assignment coarse)
  let Gout:=outgoingActualMeasuredStationary T W coarse
  ordinaryMaskedSymmetricBank N M C.gaugeStep C.spinHs C.spinStep U V W assigned F d0 χ
    C.cutF C.cutC C.η C.K C.a raw repaired assignment colRead incomingRead coarse Gin Gout z

end Step17Source.Occupied.OriginalMeasuredSymmetricGraphJan02
end
