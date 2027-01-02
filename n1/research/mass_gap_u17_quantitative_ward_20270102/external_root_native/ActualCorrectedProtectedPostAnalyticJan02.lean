import ActualExplicitStationaryMeasuredChronologyJan02
import ActualCorrectedSymGraphShapeReadJan02
import ActualExplicitOutputRawUnitSclJan02
import ActualExplicitSelectedScalarRootRebindJan02
import ActualCProtectedOuterHeldJan02
import B7ActualOldOccupiedPostOuterArgumentAndGrade432

/-! Corrected physical post-role analytic worker. Original complete
raw/protected branch selection and numerical argument/read closure
remain the pregraph actual source. No extra physical Mayer,
β, or independent wave/fit. Source candidate, native replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open Step17Source.Occupied.ActualExplicitCanonicalScalarBankJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.ExplicitSelectedScalarRootRebindJan02
open Step17Source.Occupied.ExplicitRawC234Jan02
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
  ActualNativeSignedRootedPredictor851 ActualReplicaPlaquette851
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read Key I RR:Type}
 [Fintype I][DecidableEq I][Nonempty I][Fintype RR]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩

variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (h:ActualOldOccupiedShortAxialHull432 N M)
variable (L:ℕ)(V:Config M.val)

def actualCorrectedPostRadialCoarseJan02(s:ℝ):Config M.val:=
  fun e=>if e∈h.coarse then
    actualFrameExpGroup (fun c=>s*actualCOuterCoarseLog h V e c)
  else 1

def actualCorrectedPostRadialFineJan02(z:A.used→ℝ)(s:ℝ):Config N.val:=
  fun e=>actualFrameExpGroup (fun c=>if e∈h.fine then
    s*actualCOuterRotatedFineA A h L V z e c else 0)*
    centeredReplica L (actualCorrectedPostRadialCoarseJan02 h V s) e

/-- Exactly the original protected C/D/S physical endpoint,
not the raw repaired or clipped field; equality with raw
requires original intact chart and complete same-link reads. -/
theorem actualCorrectedPostRadialCoarseOneJan02:
    actualCorrectedPostRadialCoarseJan02 h V 1=actualCOuterFilledCoarse h V:=by
  funext e
  simp [actualCorrectedPostRadialCoarseJan02,actualCOuterFilledCoarse]

theorem actualCorrectedPostRadialFineOneJan02(z:A.used→ℝ):
    actualCorrectedPostRadialFineJan02 A h L V z 1=
      actualCOuterFilledFine A h L V z:=by
  funext e
  simp [actualCorrectedPostRadialFineJan02,actualCOuterFilledFine,
    actualCorrectedPostRadialCoarseOneJan02]

variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)
local notation "C" => T.common
variable (rX rF:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (U:Config N.val)(W:Config M.val)
local notation "X" => centeredFineOfOriginal N C.gaugeStep.L C.cutF U
local notation "Y" => centeredCoarseOfOriginal M C.cutC W
local notation "f" => actualCenteredFineCut N C.gaugeStep.L C.cutF
local notation "c" => actualCenteredCoarseCut M C.cutC
local notation "Gin" => explicitIncomingBank prior C.spinStep X f rF C.a
local notation "Gout" => explicitGraphBank (generatedOut T prior) Y c rC C.gaugeStep.L C.a

/-- On the genuine protected intact hull the common compatible
reference and the raw column BOTH reduce to the same analytic
fine field. P1 is irrelevant to post graph/contour; this does
not set it equal on the ordinary Wick/region source. -/
def actualCorrectedPostUnmaskedGraphJan02(ω:ℂ):=
  actualCorrectedSymGraphExplicitJan02 C.spinHs C.spinStep X X Y f c C.η C.K C.a
    rX rF rC Gin Gout ω

def actualCorrectedPostUnmaskedContourJan02(ω:ℂ):=
  actualCorrectedSymContourExplicitJan02 C.spinHs C.spinStep X X Y f c C.η C.K C.a
    rX rF rC Gin ω

def actualCorrectedPostUnmaskedFlatContourJan02(ω:ℂ):=
  actualCorrectedSymContourExplicitJan02 C.spinHs C.spinStep (fun _=>1) (fun _=>1)
    (fun _=>1) f c C.η C.K C.a rX rF rC (Gin.scale 0) ω

/-- Same wave in log raw and flat. The original inverse residual
may itself use its zero-wave flat comparator; do not conflate. -/
def actualCorrectedPostUnmaskedContourPairJan02(ω:ℂ):=
  (actualCorrectedSymCompressionResolventBetweenIsoJan02 C.spinHs C.spinStep
    X (fun _=>1) X (fun _=>1) Y (fun _=>1) f c C.η C.K C.a
    rX rX rF rF rC rC Gin (Gin.scale 0)
    ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ ω ω 0 0).shape

/-- Exact field/wave shape transport from the physical raw
corrected split to the filled compatible short worker. This
does not say their coefficient values or physical reads agree. -/
def actualCorrectedPostGraphRawToFilledIsoJan02
    (Xraw Fraw:Paper.GaugeField N)(Wraw:Paper.GaugeField M)(ω0 ω:ℂ):
    ActualOldColorPathLiftIso432
      (actualCorrectedSymGraphExplicitJan02 C.spinHs C.spinStep Xraw Fraw Wraw
        f c C.η C.K C.a rX rF rC
        (explicitIncomingBank prior C.spinStep Fraw f rF C.a)
        (explicitGraphBank (generatedOut T prior) Wraw c rC C.gaugeStep.L C.a) ω0)
      (actualCorrectedPostUnmaskedGraphJan02 T prior rX rF rC U W ω):=by
  let gin:=explicitIncomingBank prior C.spinStep Fraw f rF C.a
  let gout:=explicitGraphBank (generatedOut T prior) Wraw c rC C.gaugeStep.L C.a
  let uG:=explicitIncomingLiftIso prior C.spinStep Fraw X f rF rF C.a
  let uGo:ActualOldColorPathLiftIso432 gout Gout:=
    ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let u:=actualCorrectedSymGraphBetweenIsoJan02 C.spinHs C.spinStep Xraw X Fraw X Wraw Y
    f c C.η C.K C.a rX rF rC gin Gin gout Gout uG uGo ω0 ω
  refine ⟨?_,?_⟩
  · simpa [actualCorrectedPostUnmaskedGraphJan02,actualCorrectedSymGraphExplicitJan02,
      actualColorGroupedOutputGraph,gin,gout] using u.shape
  · simpa [actualCorrectedPostUnmaskedGraphJan02,actualCorrectedSymGraphExplicitJan02,
      actualColorGroupedOutputGraph,gin,gout] using u.lift

/-- Rooted trace keep is transported through the original
same raw/fill path iso, not selected based on short values. -/
def actualCorrectedPostContourRootIsoJan02
    (Xraw Fraw:Paper.GaugeField N)(Wraw:Paper.GaugeField M)(ω0 ω:ℂ):
    ActualPhysicalContourRootKey
      (actualCorrectedSymContourExplicitJan02 C.spinHs C.spinStep Xraw Fraw Wraw
        f c C.η C.K C.a rX rF rC
        (explicitIncomingBank prior C.spinStep Fraw f rF C.a) ω0)≃
    ActualPhysicalContourRootKey
      (actualCorrectedPostUnmaskedContourJan02 T prior rX rF rC U W ω):=
  let gin:=explicitIncomingBank prior C.spinStep Fraw f rF C.a
  let uG:=explicitIncomingLiftIso prior C.spinStep Fraw X f rF rF C.a
  let u:=actualCorrectedSymCompressionResolventBetweenIsoJan02 C.spinHs C.spinStep
    Xraw X Fraw X Wraw Y f c C.η C.K C.a
    rX rX rF rF rC rC gin Gin uG ω0 ω 0 0
  Equiv.sigmaCongrRight (fun i=>u.shape i i)

/-- Actual regular closed scalar source in the same proof fill.
Old I uses actual old-own centered cut on U, whereas outgoing
R/J use filled W. Scl must be the literal unmasked selected
source from ActualCorrectedOutputSclUnmaskedJan02, not a newly
fitted scalar. Regional extra scalar role is not a regular
short role. -/
def actualCorrectedPostUnmaskedScalarJan02
    (priorScalar:ExplicitMeasuredScalarState N)
    (keepRi:Finset (ScalarRootKey N))(keepJi:Finset (UnitRootKey N))
    (keepRo:Finset (ScalarRootKey M))(keepJo:Finset (UnitRootKey M))
    (ω:ℂ)(loR hiR:ℝ)
    (keepLog:Finset (ActualPhysicalContourRootKey
      (actualCorrectedPostUnmaskedContourJan02 T prior rX rF rC U W ω)))
    (Scl:PathMatrix (Slot M) (Slot M)):PathMatrix (Slot M) (Slot M):=
  let Ifine:=explicitIBank priorScalar.raw (centeredCoarseOfOriginal N C.cutF U)
    keepRi keepJi C.cutF 1 C.a C.gaugeHs priorScalar.σ
  let Iin:=explicitScalarParentBank Ifine C.spinStep C.cutF C.cutC
  let Rout:=measuredScalarRout2 T prior (some priorScalar) loR hiR
  explicitPositiveScalarBank C.a C.spinStep C.cutC
    (actualCorrectedPostUnmaskedContourJan02 T prior rX rF rC U W ω)
    (actualCorrectedPostUnmaskedFlatContourJan02 T prior rX rF rC U W ω)
    (fun i=>actualCorrectedPostUnmaskedContourPairJan02 T prior rX rF rC U W ω i i)
    keepLog Scl Iin Rout Y keepRo keepJo (C.gaugeHs++[C.gaugeStep]) C.row.σout loR hiR

/-- Full color block is restored before resolving the particular
external component, with the physical endpoint frame from V
held fixed during analytic radial evaluation. -/
def actualCorrectedPostUndoEntryJan02
    (cutC:Paper.Lattice M)(i j:SpinSite M)(p q:Fin 3)(W:ActualColorBlock):ℂ:=
  actualOldOccupiedAxialUndoColor432 h V
    (actualOldOccupiedGraphPhysicalSite432 cutC i)
    (actualOldOccupiedGraphPhysicalSite432 cutC j) W p q

/-- Actual scalar/entry grade decomposition. The profile is
one real physical product at the endpoint, shared by all
grades; F is the same actual mapped label at radial s and
wave ω, with undo endpoint frames included for graph. -/
def actualCorrectedPostShortGradeJan02
    (F:ℝ→ℂ→ℂ)(outer:ℝ)(ω ζ:ℂ):ℂ:=
  if outer=0 then 0 else
    actualOldOccupiedPostGradePolynomial432
      (actualOldOccupiedPostShortGrade432 (fun s=>F s 0) outer) ζ+
    ζ*(outer:ℂ)*(F 1 ω-F 1 0)

theorem actualCorrectedPostShortGradeAtOneJan02
    (F:ℝ→ℂ→ℂ)(outer:ℝ)(ω:ℂ)
    (hflat:actualOldShortTaylor432 (fun s=>F s 0) 0=0):
    actualCorrectedPostShortGradeJan02 F outer ω 1=(outer:ℂ)*F 1 ω:=by
  unfold actualCorrectedPostShortGradeJan02
  by_cases h0:outer=0
  · simp [h0]
  · rw [if_neg h0,actualOldOccupiedPostGradeOne432 _ _ hflat]
    ring

/-- Literal exclusive raw/failed/long source. No artificial
power of ζ unless the genuine tail/seed grade is paid. -/
def actualCorrectedPostProtectedGradeJan02
    (branch:ActualOldOccupiedPostBranch432)(outer hard:ℝ)(good:Bool)
    (F:ℝ→ℂ→ℂ)(raw:ℂ→ℂ)(ω ζ:ℂ):ℂ:=
  match branch with
  | .shortSuccess=>actualCorrectedPostShortGradeJan02 F outer ω ζ
  | _=>if good then if hard=0 then 0 else (hard:ℂ)*raw ω else 0

/-- Exact wave split of any already selected exponent
coefficient. No second physical factor or scalar Mayer. -/
def actualCorrectedPostWaveSplitJan02
    (F:ℂ→ℂ)(ω:ℂ)(wave:Bool):ℂ:=if wave then F ω-F 0 else F 0

theorem actualCorrectedPostWaveSplitSumJan02(F:ℂ→ℂ)(ω:ℂ):
    actualCorrectedPostWaveSplitJan02 F ω false+
    actualCorrectedPostWaveSplitJan02 F ω true=F ω:=by
  simp [actualCorrectedPostWaveSplitJan02]
  ring

end
end Step17Source.Occupied.Marked
