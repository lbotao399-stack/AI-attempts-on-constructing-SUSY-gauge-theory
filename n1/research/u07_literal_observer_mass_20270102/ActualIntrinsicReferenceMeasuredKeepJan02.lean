import ActualIntrinsicCanonicalSampleCarrierJan02
import ActualIntrinsicReferenceBankLiftIsoJan02
import ActualExplicitStationaryMeasuredChronologyJan02

/-! Direct actual sampled countable bank shape reentry and
fixed original finite keeps. Uses the explicit recursive
LiftIso grammar; no whole-bank definitional equality through
variable powers. Source-only, native coimport pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualCommonTreeGauge851
  XuGap.ActualOriginalMaskFrozenCommonFineJan02
noncomputable section
variable {N M:ℕ+}{Read:Type}
structure ActualIntrinsicReferenceBankLiftIsoJan02
    (A B:OneSiteStepBank N M Read) where
  wick:ActualIntrinsicWickLiftIsoJan02 A.wick B.wick
  graph:ActualOldColorPathLiftIso432 A.graph B.graph
  contour:ActualOldColorPathLiftIso432 (A.contour.bank 0) (B.contour.bank 0)

variable {J TagA TagB Pad:Type}
 [Fintype J][Nonempty J][DecidableEq J]
 [Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
 [Fintype Pad][Fintype FrameOrder]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (Sref:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
variable (sample:ActualOldReverseWholeRawSample432 M.val TagA TagB FrameOrder (Link N.val) Pad)
local notation "S"=>actualIntrinsicCanonicalSampleCarrierJan02 Sref sample
local notation "C"=>Sref.template.common
variable (prior:ExplicitGraphState N)
variable (Uref Vref U V:Config N.val)(Wref W:Config M.val)
variable (assignedRef assigned:Finset (Link N.val))
variable (Fref F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
variable (rawR repairedR assignmentR colR incomingR:Link N.val→List Read)
variable (coarseR:Link M.val→List Read)
variable (raw repaired assignment col incoming:Link N.val→List Read)
variable (coarse:Link M.val→List Read)
variable (ω:ℂ)
local notation "BR"=>actualExplicitMeasuredMaskedBank Sref.template prior Uref Vref Wref
  assignedRef Fref d0 χ rawR repairedR assignmentR colR incomingR coarseR ω
local notation "BA"=>actualExplicitMeasuredMaskedBank S.template prior U V W
  assigned F d0 χ raw repaired assignment col incoming coarse ω
local notation "XR"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF (rawColumn C.gaugeStep.L Wref Uref Fref d0 χ)
local notation "XA"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF (rawColumn C.gaugeStep.L W U F d0 χ)
local notation "FR"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF
  (maskFrozenFine C.gaugeStep.L Wref Uref Vref assignedRef Fref d0 χ)
local notation "FA"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF
  (maskFrozenFine C.gaugeStep.L W U V assigned F d0 χ)
local notation "VR"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF Vref
local notation "VA"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF V
local notation "CR"=>centeredCoarseOfOriginal M C.cutC Wref
local notation "CA"=>centeredCoarseOfOriginal M C.cutC W
local notation "cf"=>actualCenteredFineCut N C.gaugeStep.L C.cutF
local notation "cc"=>actualCenteredCoarseCut M C.cutC
local notation "rXR"=>fineReadOfOriginal N C.gaugeStep.L C.cutF colR
local notation "rXA"=>fineReadOfOriginal N C.gaugeStep.L C.cutF col
local notation "rFR"=>fineReadOfOriginal N C.gaugeStep.L C.cutF
  (correctedFineRead N M C.gaugeStep.L assignedRef Fref rawR repairedR assignmentR coarseR)
local notation "rFA"=>fineReadOfOriginal N C.gaugeStep.L C.cutF
  (correctedFineRead N M C.gaugeStep.L assigned F raw repaired assignment coarse)
local notation "rVR"=>fineReadOfOriginal N C.gaugeStep.L C.cutF incomingR
local notation "rVA"=>fineReadOfOriginal N C.gaugeStep.L C.cutF incoming
local notation "rCR"=>coarseReadOfOriginal M C.cutC coarseR
local notation "rCA"=>coarseReadOfOriginal M C.cutC coarse
local notation "GiR"=>explicitIncomingBank prior C.spinStep FR cf rFR C.a
local notation "GiA"=>explicitIncomingBank prior C.spinStep FA cf rFA C.a
local notation "GoR"=>explicitGraphBank (generatedOut Sref.template prior) CR cc rCR C.gaugeStep.L C.a
local notation "GoA"=>explicitGraphBank (generatedOut S.template prior) CA cc rCA C.gaugeStep.L C.a
local notation "uGi"=>explicitIncomingLiftIso prior C.spinStep FR FA cf rFR rFA C.a

/-- GeneratedOut is the same original SOME degree-1 and degree-2
physical grammar at the SAME fixed stored spin cut, even though
its numeric stationary derivative values may depend on the actual
sample forest. No variable power occurs in this primitive graph. -/
def actualIntrinsicSampleOutputGraphLiftIsoJan02:
    ActualOldColorPathLiftIso432 GoR GoA:=
  ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩

/-- Actual masked source is direct substitution of the actual
copied physical fields, fixed reference history and real
sample/sector read registries into the original composed
W/D/contour paths. Transport their labels only, never assert
same numeric coefficient on distinct source fields. -/
def actualIntrinsicReferenceMeasuredBankLiftIsoJan02:
    ActualIntrinsicReferenceBankLiftIsoJan02 BR BA where
  wick:=actualIntrinsicSharpWickCrossSampleIsoJan02 C.spinHs C.spinStep
    XR XA FR FA VR VA CR CA cf cc C.η C.K C.a rXR rXA rFR rFA rVR rVA rCR rCA GiR GiA uGi ω ω
  graph:=actualIntrinsicGraphCrossSampleIsoJan02 C.spinHs C.spinStep
    XR XA FR FA CR CA cf cc C.η C.K C.a rXR rXA rFR rFA rCR rCA GiR GiA uGi GoR GoA
      (actualIntrinsicSampleOutputGraphLiftIsoJan02 Sref sample prior Wref W coarseR coarse) ω ω
  contour:=actualIntrinsicContourCrossSampleIsoJan02 C.spinHs C.spinStep
    XR XA FR FA CR CA cf cc C.η C.K C.a rXR rXA rFR rFA rCR rCA GiR GiA uGi ω ω

section Keep
variable {A B:OneSiteStepBank N M Read}
variable (u:ActualIntrinsicReferenceBankLiftIsoJan02 A B)

def actualIntrinsicReferenceWickKeepJan02(K:ActualOldWickSiteCommonKeep432 A.wick):
    ActualOldWickSiteCommonKeep432 B.wick:=
  actualIntrinsicWickKeepCrossSampleJan02 u.wick K

def actualIntrinsicReferenceGraphKeepJan02
    (K:∀i j,Finset (A.graph.Path i j)):∀i j,Finset (B.graph.Path i j):=
  fun i j=>(K i j).map ((u.graph.shape i j).toEmbedding)

def actualIntrinsicReferenceContourRootIsoJan02:
    ActualPhysicalContourRootKey A.contour≃ActualPhysicalContourRootKey B.contour:=
  Equiv.sigmaCongrRight (fun i=>u.contour.shape i i)

def actualIntrinsicReferenceContourKeepJan02
    (K:Finset (ActualPhysicalContourRootKey A.contour)):
    Finset (ActualPhysicalContourRootKey B.contour):=
  K.map (actualIntrinsicReferenceContourRootIsoJan02 u).toEmbedding

end Keep
end
end Step17Source.Occupied.Marked
