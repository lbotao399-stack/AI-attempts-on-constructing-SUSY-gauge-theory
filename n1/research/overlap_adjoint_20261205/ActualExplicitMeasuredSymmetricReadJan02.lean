import ActualExplicitStationaryPhysicalReadJan02
import ActualCorrectedSymTrialFlatContourReadJan02
import ActualOriginalMeasuredSymmetricGraphJan02
import ActualOriginalCorrectedFieldAgreementJan02

/-! Explicit same-law newly measured corrected symmetric primitive read source.
The only chart comparison inputs are physical raw/repaired/coarse
decoder equalities, on their exact registered reads. All primitive
shape, coefficient and same-wave flat log receipts are generated.
Native replay pending. -/
noncomputable section
namespace Step17Source.Occupied.ExplicitMeasuredSymmetricReadJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open ActualCountablePathReadAgreement432
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.ExplicitStationaryPhysicalReadJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.OriginalOneSitePrimitiveBridgeJan02
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
open Step17Source.Occupied.OriginalMeasuredVariableGraphJan02
open Step17Source.Occupied.OriginalMeasuredSymmetricGraphJan02
open Step17Source.Occupied.OriginalCorrectedFieldAgreementJan02
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualCommonTreeGauge851
open XuGap.ActualOriginalMaskFrozenCommonFineJan02

variable {N M:ℕ+}{Read Key I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)
local notation "C"=>T.common
variable (U U' V V':Config N.val)(W W':Config M.val)
variable (assigned:Finset (Link N.val))(F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
variable (raw repaired assignment colRead incomingRead:Link N.val→List Read)
variable (coarse:Link M.val→List Read)
variable {agree:Read→Prop}
variable (hsub:∀e b,b∈rawColumnRead N M C.gaugeStep.L F raw coarse e→b∈colRead e)
variable (hr:∀l,(∀b∈raw l,agree b)→U l=U' l)
variable (hv:∀l,(∀b∈repaired l,agree b)→V l=V' l)
variable (hi:∀l,(∀b∈incomingRead l,agree b)→V l=V' l)
variable (hc:∀l,(∀b∈coarse l,agree b)→W l=W' l)
local notation "D"=>actualMaskedFieldAgreement_of_original_reads N M C.gaugeStep.L C.cutF C.cutC
  assigned F d0 χ U U' V V' W W' raw repaired assignment colRead incomingRead coarse hsub hr hv hi hc
local notation "ff" => maskFrozenFine C.gaugeStep.L W U V assigned F d0 χ
local notation "ff'" => maskFrozenFine C.gaugeStep.L W' U' V' assigned F d0 χ
local notation "rf" => correctedFineRead N M C.gaugeStep.L assigned F raw repaired assignment coarse
local notation "X" => centeredFineOfOriginal N C.gaugeStep.L C.cutF (rawColumn C.gaugeStep.L W U F d0 χ)
local notation "X'" => centeredFineOfOriginal N C.gaugeStep.L C.cutF (rawColumn C.gaugeStep.L W' U' F d0 χ)
local notation "Y" => centeredFineOfOriginal N C.gaugeStep.L C.cutF ff
local notation "Y'" => centeredFineOfOriginal N C.gaugeStep.L C.cutF ff'
local notation "Vs" => centeredFineOfOriginal N C.gaugeStep.L C.cutF V
local notation "Vs'" => centeredFineOfOriginal N C.gaugeStep.L C.cutF V'
local notation "Us" => centeredCoarseOfOriginal M C.cutC W
local notation "Us'" => centeredCoarseOfOriginal M C.cutC W'
local notation "f" => actualCenteredFineCut N C.gaugeStep.L C.cutF
local notation "c" => actualCenteredCoarseCut M C.cutC
local notation "rX" => fineReadOfOriginal N C.gaugeStep.L C.cutF colRead
local notation "rY" => fineReadOfOriginal N C.gaugeStep.L C.cutF rf
local notation "rV" => fineReadOfOriginal N C.gaugeStep.L C.cutF incomingRead
local notation "rC" => coarseReadOfOriginal M C.cutC coarse
local notation "g0" => explicitIncomingBank prior C.spinStep Y f rY C.a
local notation "g0'" => explicitIncomingBank prior C.spinStep Y' f rY C.a
local notation "g1" => explicitGraphBank (generatedOut T prior) Us c rC C.gaugeStep.L C.a
local notation "g1'" => explicitGraphBank (generatedOut T prior) Us' c rC C.gaugeStep.L C.a
local notation "hGin" => explicitIncomingBankRead Y Y' rY D.compatible prior C.spinStep f C.a
local notation "hGout" => explicitGraphBankRead Us Us' rC D.coarse (generatedOut T prior) c C.gaugeStep.L C.a
local notation "A0" z=>actualExplicitMeasuredMaskedBank T prior U V W assigned F d0 χ
  raw repaired assignment colRead incomingRead coarse z
local notation "A1" z=>actualExplicitMeasuredMaskedBank T prior U' V' W' assigned F d0 χ
  raw repaired assignment colRead incomingRead coarse z

def actualExplicitMeasuredSymmetricWickRead (z:ℂ):
    ActualPhysicalWickReadAgreement432 (A0 z).wick (A1 z).wick agree :=
  actualCorrectedSymActualSharpWickReadJan02 C.spinHs C.spinStep
    X X' Y Y' Vs Vs' Us Us' f c C.η C.K C.a rX rY rV rC
    D.column D.compatible D.incoming D.coarse g0 g0' hGin z

def actualExplicitMeasuredSymmetricGraphRead (z:ℂ):
    ActualCountablePathReadAgreement432 (A0 z).graph (A1 z).graph agree :=
  actualCorrectedSymActualGraphReadJan02 C.spinHs C.spinStep
    X X' Y Y' Us Us' f c C.η C.K C.a rX rY rC D.column D.compatible D.coarse
    g0 g0' g1 g1' hGin hGout z

def actualExplicitMeasuredSymmetricContourRead (z:ℂ):
    ActualRootContourReadAgreement432 (A0 z).contour (A1 z).contour agree :=
  actualCorrectedSymActualContourReadJan02 C.spinHs C.spinStep
    X X' Y Y' Us Us' f c C.η C.K C.a rX rY rC
    g0 g0' D.column D.compatible D.coarse hGin z

/-- True same-wave reference scalar coefficient on matched selected root
labels; only the original required physical reads must agree. -/
theorem actualExplicitMeasuredSymmetricRootLogReadEq (z:ℂ)(lo hi:ℝ)
    (i:SpinCompression N M)(p:((A0 z).contour.bank 0).Path i i)
    (hp:∀e∈((A0 z).contour.bank 0).reads i i p,agree e):
    let flat0:=ordinaryMaskedSymmetricTrialFlatContour N M C.gaugeStep C.spinHs C.spinStep
      assigned F C.cutF C.cutC C.η C.K C.a raw repaired assignment colRead coarse g0 z
    let flat1:=ordinaryMaskedSymmetricTrialFlatContour N M C.gaugeStep C.spinHs C.spinStep
      assigned F C.cutF C.cutC C.η C.K C.a raw repaired assignment colRead coarse g0' z
    let pair0:=ordinaryMaskedSymmetricTrialFlatShape N M C.gaugeStep C.spinHs C.spinStep
      U V W assigned F d0 χ C.cutF C.cutC C.η C.K C.a raw repaired assignment colRead incomingRead coarse g0 g1 z
    let pair1:=ordinaryMaskedSymmetricTrialFlatShape N M C.gaugeStep C.spinHs C.spinStep
      U' V' W' assigned F d0 χ C.cutF C.cutC C.η C.K C.a raw repaired assignment colRead incomingRead coarse g0' g1' z
    actualRootLogPathDifference (A0 z).contour flat0 pair0 lo hi i p=
      actualRootLogPathDifference (A1 z).contour flat1 pair1 lo hi i
        ((actualExplicitMeasuredSymmetricContourRead T prior U U' V V' W W' assigned F d0 χ
          raw repaired assignment colRead incomingRead coarse hsub hr hv hi hc z).atZero.shape i i p) :=
  actualCorrectedSymTrialRootLogDifferenceReadEqJan02 C.spinHs C.spinStep
    X X' Y Y' Us Us' f c C.η C.K C.a rX rY rC
    g0 g0' D.column D.compatible D.coarse hGin z lo hi i p hp

/-- Flat comparator shape and reads independent of physical chart values;
the actual complete prior measured labels are retained at zero. -/
def actualExplicitMeasuredSymmetricTrialFlatRead (z:ℂ):
    ActualRootContourReadAgreement432
      (ordinaryMaskedSymmetricTrialFlatContour N M C.gaugeStep C.spinHs C.spinStep
        assigned F C.cutF C.cutC C.η C.K C.a raw repaired assignment colRead coarse g0 z)
      (ordinaryMaskedSymmetricTrialFlatContour N M C.gaugeStep C.spinHs C.spinStep
        assigned F C.cutF C.cutC C.η C.K C.a raw repaired assignment colRead coarse g0' z)
      (fun _=>True) :=
  actualCorrectedSymTrialFlatContourReadJan02 C.spinHs C.spinStep f c C.η C.K C.a
    rX rY rC g0 g0' hGin z

/-- The exact same-wave raw/flat path square on the true measured labels.
Used in scalar root label identity to retain flat reads as well as raw. -/
theorem actualExplicitMeasuredSymmetricTrialPairSquare (z:ℂ)(i:SpinCompression N M)
    (p:((A0 z).contour.bank 0).Path i i):
    let H:=actualExplicitMeasuredSymmetricContourRead T prior U U' V V' W W' assigned F d0 χ
      raw repaired assignment colRead incomingRead coarse hsub hr hv hi hc z
    let HF:=actualExplicitMeasuredSymmetricTrialFlatRead T prior U U' V V' W W' assigned F d0 χ
      raw repaired assignment colRead coarse hr hv hc z
    let u:=ordinaryMaskedSymmetricTrialFlatShape N M C.gaugeStep C.spinHs C.spinStep
      U V W assigned F d0 χ C.cutF C.cutC C.η C.K C.a raw repaired assignment colRead incomingRead coarse g0 g1 z
    let v:=ordinaryMaskedSymmetricTrialFlatShape N M C.gaugeStep C.spinHs C.spinStep
      U' V' W' assigned F d0 χ C.cutF C.cutC C.η C.K C.a raw repaired assignment colRead incomingRead coarse g0' g1' z
    HF.atZero.shape i i (u i p)=v i (H.atZero.shape i i p) := by
  dsimp only
  change (actualCorrectedSymLiteralActualResolventReadJan02 C.spinHs C.spinStep
    (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1)
    f c C.η C.K C.a rX rY rC (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
    (g0.scale 0) (g0'.scale 0) (actualOldHistoryFlatStationaryAgreement432 g0 g0' hGin) z 0).liftIso.shape i i _ =
    _ ((actualCorrectedSymLiteralActualResolventReadJan02 C.spinHs C.spinStep
      X X' Y Y' Us Us' f c C.η C.K C.a rX rY rC D.column D.compatible D.coarse
      g0 g0' hGin z 0).liftIso.shape i i p)
  rw [actualCorrectedSymResolventReadLiftIsoJan02,actualCorrectedSymResolventReadLiftIsoJan02]
  exact actualCorrectedSymTrialFlatResolventShapeSquareJan02 C.spinHs C.spinStep
    X X' Y Y' Us Us' f c C.η C.K C.a rX rY rC g0 g0' hGin.liftIso z z 0 i i p

end Step17Source.Occupied.ExplicitMeasuredSymmetricReadJan02
end
