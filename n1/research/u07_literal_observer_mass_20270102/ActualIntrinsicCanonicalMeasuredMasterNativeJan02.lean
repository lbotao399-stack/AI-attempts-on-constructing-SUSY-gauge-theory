import ActualIntrinsicCanonicalRegionScalarNativeJan02
import ActualExplicitMasterNumericReentryJan02
import ActualExplicitMeasuredWickExternalJan02
import ActualCorrectedUniformWickFiniteWitnessesJan02
import ActualCorrectedOutputSclUnmaskedJan02

/-! Literal original complete structural W/D/SL local source
on the canonical physical sector. The original master
definitions are reused on its actual assigned padded field
and native finite keeps, not a free local bank callback or
selected globally admitted witness. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.OriginalMeasuredSymmetricGraphJan02
open Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.ExplicitSelectedScalarRootRebindJan02
open Step17Source.Occupied.IntrinsicRegionalScalarKeyJan02
open XuGap XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualCommonTreeGauge851 XuGap.ActualOutputBadMagnitudeCoverage851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}{J:Type}[Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
local notation "FS"=>Slot N.val
local notation "NS"=>Slot M.val
local notation "PS"=>Paper.ActualAuthorGeneratedExteriorRead432.Slot M
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕NativeSite M.val)
variable [LinearOrder RawSeed][LinearOrder FS][LinearOrder (NativeSite M.val)]
variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "T"=>S.template
local notation "C"=>T.common
variable (V:Config M.val)(v:ActualPhysicalRowScalars)(cut:ℕ)(Qcopy:Config M.val)
variable (bits:ActualIntrinsicSeedBitQueryJan02
  (F:=RegisteredFace N.val)(B:=RegisteredBond M.val)(Site:=NativeSite M.val))
variable (b:ℕ)(priority:RawSeed→ℝ)
variable (d0:ℝ)(χ:ℝ→ℝ)
local notation "fcut"=>actualCenteredFineCut N C.gaugeStep.L C.cutF
local notation "X"=>actualExplicitCopiedInputQJan02 T V v cut Qcopy actualFirstIdentityChannel432
local notation "A"=>actualChosenSeeds bits.fineYes bits.noiseYes (actualOutputBadSites X)
local notation "sites"=>generatedSeedSites X C.gaugeStep.L (id:NativeSite M.val→NativeSite M.val)
  bits.fineYes bits.noiseYes (actualOutputBadSites X)
local notation "stencil"=>actualIntrinsicCanonicalDeclaredStencilJan02 S V v cut Qcopy bits fcut b
local notation "Regions"=>actualCorrectedOwnerRegionRosterJan02 sites b
  (Finset.univ:Finset ↥A) stencil
local notation "Rank"=>Fin Regions.card
local notation "order"=>actualIntrinsicCanonicalRegionOrderJan02 S V v cut Qcopy bits fcut b priority
local notation "regionOf"=>actualIntrinsicCanonicalRegionOfJan02 S V v cut Qcopy bits fcut b priority
local notation "rawOwner"=>actualIntrinsicCanonicalRegionOwnerRawJan02 S V v cut Qcopy bits fcut b priority
local notation "F0"=> (⟨C.forest.root,C.forest.route,C.forest.endpoint,C.forest.rootPath⟩:CommonForest N.val)
local notation "assigned"=>actualIntrinsicAssignedFromPadJan02 X C.gaugeStep.L fcut b
  bits.fineYes bits.noiseYes (actualOutputBadSites X)
local notation "raw"=>fun e:Link N.val=>[ActualOldPhysicalRead432.raw e]
local notation "repair"=>fun e:Link N.val=>[ActualOldPhysicalRead432.incoming e]
local notation "coarse"=>fun e:Link M.val=>[ActualOldPhysicalRead432.coarse e]
local notation "assignment"=>actualIntrinsicAssignmentSiteReadsJan02 X C.gaugeStep.L fcut b
local notation "rF"=>fineReadOfOriginal N C.gaugeStep.L C.cutF
  (correctedFineRead N M C.gaugeStep.L assigned F0 raw repair assignment coarse)
local notation "rVs"=>fineReadOfOriginal N C.gaugeStep.L C.cutF repair
local notation "query"=>actualCorrectedRegionStoredQueryJan02 fcut
  (actualRegionStoredPadQuerySiteReadsJan02 X C.gaugeStep.L fcut b)
local notation "Fm"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF
  (maskFrozenFine C.gaugeStep.L (fun _=>1) (fun _=>1) (fun _=>1) assigned F0 d0 χ)
local notation "Vm"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF (fun _=>1)

variable (prior:ExplicitGraphState N)(priorScalar:ExplicitMeasuredScalarState N)(lo hi:ℝ)(ω:ℂ)
local notation "incoming"=>repair
local notation "colRead"=>fun e:Link N.val=>
  ([ActualOldPhysicalRead432.column e]:List Read)++rawColumnRead N M C.gaugeStep.L F0 raw coarse e
local notation "BM"=>actualExplicitMeasuredMaskedBank T prior
  (fun _=>1) (fun _=>1) (fun _=>1) assigned F0 d0 χ
  raw repair assignment colRead incoming coarse ω
local notation "BMext"=>actualExplicitMeasuredMaskedWickExternalJan02 T prior
  (fun _=>1) (fun _=>1) (fun _=>1) assigned F0 d0 χ
  raw repair assignment colRead incoming coarse ω
local notation "gM"=>explicitIncomingBank prior C.spinStep Fm
  (actualCenteredFineCut N C.gaugeStep.L C.cutF) rF C.a
local notation "gMout"=>explicitGraphBank (generatedOut T prior)
  (centeredCoarseOfOriginal M C.cutC (fun _=>1)) (actualCenteredCoarseCut M C.cutC)
  (coarseReadOfOriginal M C.cutC coarse) C.gaugeStep.L C.a
local notation "flatM"=>ordinaryMaskedSymmetricTrialFlatContour N M C.gaugeStep
  C.spinHs C.spinStep assigned F0 C.cutF C.cutC C.η C.K C.a
  raw repair assignment colRead coarse gM ω
local notation "pairM"=>ordinaryMaskedSymmetricTrialFlatShape N M C.gaugeStep
  C.spinHs C.spinStep (fun _=>1) (fun _=>1) (fun _=>1) assigned F0 d0 χ
  C.cutF C.cutC C.η C.K C.a raw repair assignment colRead incoming coarse gM gMout ω

-- These are the ORIGINAL common immutable stage finite
-- keeps in the true measured physical path labels. At this
-- structural source, never choose by numerical coefficient.
variable (commonKeep:ActualOldWickSiteCommonKeep432 BM.wick)
variable (keepG:∀i j,Finset (BM.graph.Path i j))
variable (keepLog:Finset (ActualPhysicalContourRootKey BM.contour))
local notation "keepW"=>actualOldWickSiteCommonSelection432 BMext commonKeep
local notation "masterSlot"=>actualExplicitMasterAuthorCoarseEquivJan02 M C.cutC
local notation "DM0"=>actualOldResolvedColorPath432 BM.graph keepG masterSlot masterSlot

/-- Canonical local actual W path source in the same native
fine/coarse slot coordinates and literal common keep. -/
def actualIntrinsicCanonicalWickMasterNativeJan02:ActualOldResolvedWick432 N M Read:=
  actualOldResolveWick432 N M C.spinStep.L C.cutF C.cutC BM.wick keepW

def actualIntrinsicCanonicalWickMasterExternalJan02:=
  actualOldResolvedWickSiteCommonExternal432 BMext commonKeep C.spinStep.L C.cutF C.cutC

/-- Canonical local same actual retained graph bank. Original
D emits both physical coarse-site endpoints even for an
identity or empty direct path. No extra exterior letter. -/
local notation "DM"=>({shape:=DM0.bank,coeff:=fun (_:Unit) i j p=>DM0.bank.coef i j p}:
  ActualHeldPathFamily Unit PS PS)
def actualIntrinsicCanonicalGraphMasterNativeJan02:ActualHeldPathFamily Unit NS NS:=
  actualOldNativeCoarseHeldPath432 M C.cutC DM

def actualIntrinsicCanonicalGraphMasterReadsJan02:
    ActualPathReadRegistry432 (actualOldNativeCoarseHeldPath432 M C.cutC DM).shape Read:=
  fun i j p=>actualOldNativeCoarseHeldReads432 M C.cutC DM DM0.reads i j p++
    [ActualOldPhysicalRead432.coarseSite i.1,ActualOldPhysicalRead432.coarseSite j.1]

variable (keepRi:Finset (ScalarRootKey N))(keepJi:Finset (ActualFirstStationaryUnitRootKey N))
variable (keepRo:Finset (ScalarRootKey M))(keepJo:Finset (ActualFirstStationaryUnitRootKey M))
variable (meshes:ActualFlagshipBareRectangleMeshFamily432 C.gaugeStep)
variable (X3:ActualClassicalC3CoverKey432 M×ActualStationaryHChannel→Finset (Paper.Lattice M))
variable (X4:ActualClassicalC4CoverKey432 M×ActualStationaryHChannel→Finset (Paper.Lattice M))
variable (SclKeep:Finset (ActualOldOutputSclKey432 M))
local notation "SclWeight"=>actualCorrectedSclDirectWeightJan02 S meshes C.a
local notation "SclWeightNonneg"=>actualCorrectedSclDirectWeight_nonnegJan02 S meshes C.a
local notation "Scl0"=>actualExplicitOutputSclSelectedPathJan02 S meshes V v X3 X4
  SclKeep SclWeight SclWeightNonneg
local notation "oldF"=>centeredCoarseOfOriginal N C.cutF
  (maskFrozenFine C.gaugeStep.L (fun _=>1) (fun _=>1) (fun _=>1) assigned F0 d0 χ)
local notation "oldRead"=>coarseReadOfOriginal N C.cutF
  (correctedFineRead N M C.gaugeStep.L assigned F0 raw repair assignment coarse)
local notation "Rin"=>priorScalar.raw
local notation "Rout"=>measuredScalarRout2 T prior (some priorScalar) lo hi
local notation "Ifine"=>explicitIBank Rin oldF keepRi keepJi C.cutF 1 C.a C.gaugeHs priorScalar.σ
local notation "Iin"=>explicitScalarParentBank Ifine C.spinStep C.cutF C.cutC
local notation "rIin"=>explicitScalarParentReads Ifine C.spinStep C.cutF C.cutC
  (explicitIReads Rin oldF oldRead keepRi keepJi C.cutF 1 C.a C.gaugeHs priorScalar.σ)
local notation "Rfield"=>centeredCoarseOfOriginal M C.cutC (fun _=>1)

/-- Original base SL on the actual canonical measured master:
Rout/J, paired raw-minus-flat root Log, literal raw Scl at
held V, and signed original incoming I. The master values
serve only labelled structural/read source; actual physical
local coefficients are evaluated on the same used chart. -/
def actualIntrinsicCanonicalScalarBaseMasterJan02:PathMatrix PS PS:=
  explicitPositiveScalarBank C.a C.spinStep C.cutC BM.contour flatM pairM
    keepLog Scl0 Iin Rout Rfield keepRo keepJo
    (C.gaugeHs++[C.gaugeStep]) C.row.σout lo hi
local notation "Base"=>actualIntrinsicCanonicalScalarBaseMasterJan02 S V v cut Qcopy bits
  b d0 χ prior priorScalar lo hi ω keepLog keepRi keepJi keepRo keepJo meshes X3 X4 SclKeep

def actualIntrinsicCanonicalScalarBaseMasterReadsJan02:ActualPathReadRegistry432 Base Read:=
  explicitPositiveScalarReads C.a C.spinStep C.cutC BM.contour flatM pairM
    keepLog Scl0 Iin Rout Rfield keepRo keepJo
    (C.gaugeHs++[C.gaugeStep]) C.row.σout lo hi
    (coarseReadOfOriginal M C.cutC coarse)
    (actualExplicitOutputSclSelectedReadsJan02 S meshes V v X3 X4 SclKeep
      SclWeight SclWeightNonneg (fun _=>[]))
    rIin

/-- Full actual canonical scalar source, with no free base
bank. Native coarse slot reindex and intrinsic regional path
inverse remain the original canonical holder's operations. -/
def actualIntrinsicCanonicalCompleteScalarNativeJan02:ActualHeldPathFamily Unit NS NS:=
  actualIntrinsicCanonicalScalarMasterNativeJan02 S V v cut Qcopy bits b priority d0 χ
    Rin keepRi keepJi priorScalar.σ Base

def actualIntrinsicCanonicalCompleteScalarReadsJan02:
    ActualPathReadRegistry432
      (actualIntrinsicCanonicalCompleteScalarNativeJan02 S V v cut Qcopy bits b priority d0 χ
        prior priorScalar lo hi ω keepLog keepRi keepJi keepRo keepJo meshes X3 X4 SclKeep).shape Read:=
  actualIntrinsicCanonicalScalarMasterReadsJan02 S V v cut Qcopy bits b priority d0 χ
    Rin keepRi keepJi priorScalar.σ Base
    (actualIntrinsicCanonicalScalarBaseMasterReadsJan02 S V v cut Qcopy bits b d0 χ
      prior priorScalar lo hi ω keepLog keepRi keepJi keepRo keepJo meshes X3 X4 SclKeep)

end
end Step17Source.Occupied.Marked
