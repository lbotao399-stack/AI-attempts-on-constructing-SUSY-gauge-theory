import ActualCorrectedStationaryColorProjectionJan02
import ActualExplicitCanonicalStationaryBankJan02
import ActualCorrectedSymmetricWickJan02
import ActualOriginalMeasuredSymmetricGraphJan02
import ActualOriginalMaskFrozenScalarLedgerJan02
import ActualExplicitCanonicalScalarBankJan02

/-! Same physical stationary graph measurement with explicit finite
candidate reference completion. No fitted pre-existing graph is edited.
The actual previous row is carried in chronological graph state; the
current generated row is read from the complete real original symmetric
stationary source with zero wave and the complete lower subtraction.
Source only: analytic derivative/physical chart receipts and strict
native replay remain to be supplied. -/
noncomputable section
namespace Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.OriginalMeasuredSymmetricGraphJan02
open Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open Step17Source.Occupied.ActualExplicitCanonicalScalarBankJan02
open Step17Source.Occupied.OriginalCorrectedFieldAgreementJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualCommonTreeGauge851
open XuGap.ActualOriginalMaskFrozenCommonFineJan02

structure ExplicitMeasuredGraphRows (N : ℕ+) where
  cut : Paper.Lattice N
  first : PhysicalRawDegreeRow N 1
  second : PhysicalRawDegreeRow N 2

/-- Bare history uses none, hence the original empty label bank.
A generated graph stores its own physical measurement cut. -/
abbrev ExplicitGraphState (N : ℕ+) := Option (ExplicitMeasuredGraphRows N)

variable {N : ℕ+} {Read : Type}
def explicitGraphBank (G : ExplicitGraphState N)
    (U : Paper.GaugeField N) (cut : Paper.Lattice N)
    (r : ActualStationaryLink N → List Read) (stride : ℕ) (a : ℝ) :
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  match G with
  | none => ActualCountableColorPath.zero
  | some g =>
    (actualExplicitPhysicalGraphAverage 1 U r g.cut cut stride a (actualRawGraphColorProjectFirstJan02 g.first)).add
      (actualExplicitPhysicalGraphAverage 2 U r g.cut cut stride a (actualRawGraphColorProjectSecondJan02 g.second))

/-- Same own-old centered chart as the actual ordinary incoming
stationary bank, before the actual coarse transfer. -/
def explicitIncomingBank (G : ExplicitGraphState N) (s : ActualSmoothOccupiedStep)
    (X : Paper.GaugeField N) (cut : Paper.Lattice N)
    (r : ActualStationaryLink N → List Read) (a : ℝ) :
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  let c : Paper.Lattice N := fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  let oldU : Paper.GaugeField N := fun e=>X (e.1+c,e.2)
  let oldRead : ActualStationaryLink N → List Read := fun e=>r (e.1+c,e.2)
  let old := explicitGraphBank G oldU (cut-c) oldRead 1 a
  actualOldHistoryStationaryReindex432 old (fun i=>(i.1-c,i.2))

/-- For this explicit finite candidate only, all path and lift
labels are independent of the physical input values and query map.
Eliminate the actual prior option before using definitional refl. -/
def explicitIncomingLiftIso (G : ExplicitGraphState N) (s : ActualSmoothOccupiedStep)
    (U V : Paper.GaugeField N) (cut : Paper.Lattice N)
    (rU rV : ActualStationaryLink N→List Read) (a : ℝ) :
    ActualOldColorPathLiftIso432
      (explicitIncomingBank G s U cut rU a)
      (explicitIncomingBank G s V cut rV a) := by
  cases G <;> exact ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩

variable {M : ℕ+} {Key I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable (T : ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior : ExplicitGraphState N)
local notation "C" => T.common

/-- Actual stationary fine germ X0 from original gauge/forest/priorC3
and actual W0, with raw/compatible coincident in the admitted
stationary collar. Gin comes from exactly the previous candidate
state on its own shifted chart. No use of old canonical decoder. -/
def actualExplicitStationaryGraphSource (out : ExplicitGraphState M)
    (B : FirstStationaryPotential M) :
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read :=
  let X0 := T.X0 B
  let W0 := T.W0 B
  let Gin := explicitIncomingBank prior C.spinStep X0 C.spinCutF C.spinReadX C.a
  let Gout := explicitGraphBank out W0 C.spinCutC C.spinReadC C.spinStep.L C.a
  actualCorrectedSymGraphExplicitJan02 C.spinHs C.spinStep X0 X0 W0
    C.spinCutF C.spinCutC C.η C.K C.a C.spinReadX C.spinReadX C.spinReadC Gin Gout 0

abbrev PhysicalMark (M : ℕ+) := ActualStationaryLink M × Fin 3

def actualPhysicalBasis (e : PhysicalMark M) : FirstStationaryPotential M :=
  fun q=>if q=e then 1 else 0

/-- The actual first full periodic physical signed derivative, retaining
all actual cover path lifts and AP factors in signed. The normalized
color covariance/forest law is the original complete stationary source,
not an independently fitted row. -/
def measuredFirst : PhysicalRawDegreeRow M 1 :=
  fun i j args colors c e =>
    fderiv ℝ (fun B : FirstStationaryPotential M =>
      (actualExplicitStationaryGraphSource T prior none B).signed (i,c) (j,e))
      0 (actualPhysicalBasis (args 0,colors 0))

def firstState : ExplicitGraphState M :=
  some ⟨C.spinCutC,measuredFirst T prior,fun _ _ _ _ _ _=>0⟩

/-- The exact complete varying projection of generated G1 is already in
the actual graph source. This residual's symmetric second Taylor
coefficient uses the 1/2 once for ordered Hessian arguments. -/
def measuredSecond : PhysicalRawDegreeRow M 2 :=
  fun i j args colors c e =>
   (1/2:ℂ)*fderiv ℝ (fun B : FirstStationaryPotential M =>
      fderiv ℝ (fun D : FirstStationaryPotential M =>
        (actualExplicitStationaryGraphSource T prior (firstState T prior) D).signed (i,c) (j,e))
        B (actualPhysicalBasis (args 0,colors 0)))
      0 (actualPhysicalBasis (args 1,colors 1))

def generatedOut : ExplicitGraphState M :=
  some ⟨C.spinCutC,measuredFirst T prior,measuredSecond T prior⟩

/-- Same actual fixed-collar zero-wave stationary log. Graph Gin is
the explicit preceding state, not the imported canonical bank. -/
def actualExplicitStationaryContour (B : FirstStationaryPotential M) :
    ActualRootContourPathFamily (SpinCompression N M) Read :=
  let X0 := T.X0 B
  let W0 := T.W0 B
  let Gin := explicitIncomingBank prior C.spinStep X0 C.spinCutF C.spinReadX C.a
  actualCorrectedSymContourExplicitJan02 C.spinHs C.spinStep X0 X0 W0
    C.spinCutF C.spinCutC C.η C.K C.a C.spinReadX C.spinReadX C.spinReadC Gin 0

/-- Actual complete zero-wave contour shape at two stationary
physical fields. Use original symmetric compression/resolvent
isomorphism, not a definitional equality of the complete contour. -/
def actualExplicitStationaryContourAtZeroIso (B : FirstStationaryPotential M) :
    ActualOldColorPathLiftIso432
      ((actualExplicitStationaryContour T prior B).bank 0)
      ((actualExplicitStationaryContour T prior 0).bank 0) :=
  let X:=T.X0 B
  let X0:=T.X0 0
  let W:=T.W0 B
  let W0:=T.W0 0
  let Gin:=explicitIncomingBank prior C.spinStep X C.spinCutF C.spinReadX C.a
  let Gin0:=explicitIncomingBank prior C.spinStep X0 C.spinCutF C.spinReadX C.a
  let uG:=explicitIncomingLiftIso prior C.spinStep X X0 C.spinCutF C.spinReadX C.spinReadX C.a
  actualCorrectedSymCompressionResolventBetweenIsoJan02 C.spinHs C.spinStep
    X X0 X X0 W W0 C.spinCutF C.spinCutC C.η C.K C.a
    C.spinReadX C.spinReadX C.spinReadX C.spinReadX C.spinReadC C.spinReadC
    Gin Gin0 uG 0 0 0 0

/-- Literal rooted NEGATIVE stationary log. actualRootLogPathCoeff
uses (Gram−ζ)^−1 and the explicit −1/2 contour sign, hence gives
POSITIVE +1/2 log Gram = log λ. Therefore stationary subtraction
is flat minus raw, not the positive physical Log bank's raw
minus flat. Actual AP winding signs are already inside resolvents. No further
AP factor is attached to this scalar closed physical root. Full
compatible summability/shape of the admitted contour remains a proof
obligation; the definition does not replace it by a formal cyclic trace. -/
def actualExplicitStationaryNegativeLogRoot (lo hi : ℝ)
    (o : Paper.Lattice M) (B : FirstStationaryPotential M) : ℂ :=
  let A := actualExplicitStationaryContour T prior B
  let A0 := actualExplicitStationaryContour T prior 0
  ∑' p : ActualPhysicalContourRootKey A,
    if actualCompressionRootParent C.gaugeStep.L p.1=o then
      actualRootLogPathCoeff A0 lo hi p.1
        ((actualExplicitStationaryContourAtZeroIso T prior B).shape p.1 p.1 p.2) -
      actualRootLogPathCoeff A lo hi p.1 p.2
    else 0

structure ExplicitMeasuredScalarState (N : ℕ+) where
  raw : ActualStationaryScalarTensor N
  σ : ℝ

/-- Exact preceding own-centred scalar root and actual parent routing.
Bare has no incoming scalar. The actual old gauge history is taken
from the same physical template, and the original old unit metric is
evaluated on exactly the same old field and state. -/
def explicitIncomingScalarRoot (P : Option (ExplicitMeasuredScalarState N))
    (o : Paper.Lattice M) (B : FirstStationaryPotential M) : ℂ :=
  match P with
  | none => 0
  | some p =>
    let c : Paper.Lattice N := fun _=>(((C.spinStep.L-1)/2:ℕ):ZMod N.val)
    let oldX : Paper.GaugeField N := fun e=>T.X0 B (e.1+c,e.2)
    ∑ u : Paper.Lattice N,if actualOrdinaryScalarParent C.spinStep.L (u+c)=o then
      explicitScalarIRoot p.raw oldX C.gaugeHs p.σ u else 0

/-- Same actual incoming I plus rooted negative log, ordered half
Hessian convention of original actual stationary scalar jet.
The new canonical scalar decoder is explicit and its ordinary
moment extraction takes the original unit metric only once. -/
def measuredScalarRout2
    (P : Option (ExplicitMeasuredScalarState N)) (lo hi : ℝ) :
    ActualStationaryScalarTensor M :=
  fun o es cs =>
    firstStationaryMarkedJet 2 (explicitIncomingScalarRoot T P o) es cs +
    firstStationaryMarkedJet 2 (actualExplicitStationaryNegativeLogRoot T prior lo hi o) es cs

def measuredScalarUf (P : Option (ExplicitMeasuredScalarState N)) (lo hi : ℝ) : ℝ :=
  candidateUf (measuredScalarRout2 T prior P lo hi)

def generatedScalarOut (P : Option (ExplicitMeasuredScalarState N))
    (σout lo hi : ℝ) : ExplicitMeasuredScalarState M :=
  ⟨measuredScalarRout2 T prior P lo hi,σout⟩

/-- Actual ordinary physical trial uses same generated output and previous
explicit input, never re-measures on the selected chart. Corrected
mask-frozen Fsigma, raw X and true Vstar remain distinct. -/
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
def actualExplicitMeasuredMaskedBank
    (U V : Config N.val) (W : Config M.val) (assigned : Finset (Link N.val))
    (F : CommonForest N.val) (d0 : ℝ) (χ : ℝ→ℝ)
    (raw repaired assignment colRead incomingRead : Link N.val→List Read)
    (coarse : Link M.val→List Read) (z : ℂ) : OneSiteStepBank N M Read :=
  let Fσ := maskFrozenFine C.gaugeStep.L W U V assigned F d0 χ
  let rF := correctedFineRead N M C.gaugeStep.L assigned F raw repaired assignment coarse
  let Gin := explicitIncomingBank prior C.spinStep
    (centeredFineOfOriginal N C.gaugeStep.L C.cutF Fσ)
    (actualCenteredFineCut N C.gaugeStep.L C.cutF)
    (fineReadOfOriginal N C.gaugeStep.L C.cutF rF) C.a
  let Gout := explicitGraphBank (generatedOut T prior)
    (centeredCoarseOfOriginal M C.cutC W) (actualCenteredCoarseCut M C.cutC)
    (coarseReadOfOriginal M C.cutC coarse) C.gaugeStep.L C.a
  ordinaryMaskedSymmetricBank N M C.gaugeStep C.spinHs C.spinStep U V W assigned F d0 χ
    C.cutF C.cutC C.η C.K C.a raw repaired assignment colRead incomingRead coarse Gin Gout z

end Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
end
