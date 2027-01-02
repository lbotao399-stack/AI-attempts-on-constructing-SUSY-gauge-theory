import ActualIntrinsicCanonicalRegionScalarNativeJan02
import ActualIntrinsicHeaderAssignedReplayJan02
import ActualIntrinsicAbsoluteLabelTransportJan02
import ActualIntrinsicLocalOuterLegalJan02
import ActualIntrinsicLocalPriorReadSourceJan02
import ActualIntrinsicCanonicalPayloadFromHeaderJan02
import ActualIntrinsicCanonicalPriorGuardSelectionJan02
import ActualExplicitOriginalPackingCompatibilityJan02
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

section ActualLocalHeader
open ActualExplicitProvenanceChainFiberJan02
variable {E K Ticket Mark:Type}[Fintype E][DecidableEq E][DecidableEq K][DecidableEq Ticket]
  [Fintype Mark][LinearOrder Mark]
variable [LinearOrder (SignedSlot FS)][LinearOrder NS][DecidableEq NS][LinearOrder (SignedSlot NS)]
local notation "DG"=>actualIntrinsicCanonicalGraphMasterNativeJan02 S V v cut Qcopy bits
  b d0 χ prior ω keepG
local notation "SC"=>actualIntrinsicCanonicalCompleteScalarNativeJan02 S V v cut Qcopy bits
  b priority d0 χ prior priorScalar lo hi ω keepLog keepRi keepJi keepRo keepJo meshes X3 X4 SclKeep
local notation "W0"=>actualIntrinsicCanonicalWickMasterNativeJan02 S V v cut Qcopy bits
  b d0 χ prior ω commonKeep
local notation "DP"=>DG.shape
local notation "SP"=>SC.shape
local notation "nat" F=>actualFinitePathReindex432 F
  (actualOldNativeAuthorCoarseSlot432 M C.cutC) (actualOldNativeAuthorCoarseSlot432 M C.cutC)
local notation "Rref"=>referenceParentShape Rin keepRi keepJi C.a C.gaugeHs priorScalar.σ
  C.spinStep C.cutF C.cutC
local notation "RP" j=>regionalParentDifference Rin keepRi keepJi C.a C.gaugeHs priorScalar.σ
  C.spinStep C.cutF C.cutC Fm Vm regionOf j
local notation "iso" j i k=>actualParentShapeIso Rin keepRi keepJi C.a C.gaugeHs priorScalar.σ
  C.spinStep C.cutF C.cutC Fm Vm regionOf j
  (actualOldNativeAuthorCoarseSlot432 M C.cutC i) (actualOldNativeAuthorCoarseSlot432 M C.cutC k)
local notation "ownerCode"=>actualIntrinsicCanonicalRegionOwnerEmbeddingJan02 S V v cut Qcopy bits b priority
local notation "SI"=>intrinsicScalarShape (Seed:=RawSeed) (nat Base) (nat Rref)
local notation "ExpStatic"=>ActualStageExponentKey DP SI E
local notation "ExpActual"=>ActualStageExponentKey DP SP E
local notation "KS"=>Finset RawSeed⊕(K⊕(Option Ticket⊕(ExpStatic×ℕ)))
local notation "KA"=>Finset RawSeed⊕(K⊕(Option Ticket⊕(ExpActual×ℕ)))
local notation "Basis"=>Finset (SignedSlot FS)
variable (stageCut:ExpStatic→ℕ)(Kall:Finset K)(Tall:Finset Ticket)
variable (staticRows:List (KS×List (Option (KS×Basis×Finset Mark))))
local notation "ActualRows"=>List (KA×List (Option (KA×Basis×Finset Mark)))

/-- Exact local original stage rank decode of the immutable
static first/key records onto THIS actual physical W/D/SL
source. Actual base and regional scalar shape inverse,
original pre-fit fixed physical key order, every first
record (including genuinely zero legs) preserved. -/
def actualIntrinsicCanonicalFirstRowsNativeDecodeJan02:Option ActualRows:=
  actualIntrinsicStaticFirstRowsFixedRankDecodeJan02 DP (nat Base) (nat Rref) SP
    (fun j=>nat (RP j)) ownerCode (fun j i k=>iso j i k)
    (fun _ _=>Equiv.refl _) stageCut Kall Tall staticRows

local notation "actualOwners"=>Finset.univ.image (originalFullSeedOwner851 sites (b:ℝ))
local notation "rawOwn"=>actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy bits (b:ℝ)
local notation "Header" rows=>ActualIntrinsicStaticLocalHeaderJan02 DG SC rows actualOwners rawOwn
local notation "DecodedRows"=>actualIntrinsicCanonicalFirstRowsNativeDecodeJan02 S V v cut Qcopy bits
  b priority d0 χ prior priorScalar lo hi ω keepG keepLog keepRi keepJi keepRo keepJo meshes X3 X4 SclKeep
  stageCut Kall Tall staticRows

/-- Actual native finite local header constructed without a
global coefficient branch or an outside witness. Complete
actual mandatory owner image is computed physically; only
requested raw owner keys, local K/O and true original
numbered exponent copies enter the selected gas bank. -/
def actualIntrinsicCanonicalHeaderFromStaticRowsJan02:
    Option (Σ rows:ActualRows,Header rows):=do
  let rows←DecodedRows
  let H←actualIntrinsicStaticLocalHeaderBuildJan02 DG SC rows actualOwners rawOwn
  pure ⟨rows,H⟩

variable (labels:List (ActualExplicitAbsoluteSlotLabelJan02
  (actualOldResolvedOpen432 N M W0).bank (actualOldResolvedPair432 N M W0).bank))
local notation "Assigned" rows H=>ActualIntrinsicHeaderAssignedDataJan02
  DG SC rows actualOwners rawOwn H W0 labels

/-- Same actual canonical W native assignment source on the
first decoded header. Exact local raw/send/input/matching
gates from the original three-list source. All roles remain
ordered physical original labels, not reconstructed from
a global p:GB. -/
def actualIntrinsicCanonicalHeaderAndAssignedJan02:
    Option (Σ rows:ActualRows,Σ H:Header rows,Assigned rows H):=do
  let rowsH←actualIntrinsicCanonicalHeaderFromStaticRowsJan02 S V v cut Qcopy bits
    b priority d0 χ prior priorScalar lo hi ω keepG keepLog keepRi keepJi keepRo keepJo meshes X3 X4 SclKeep
    stageCut Kall Tall staticRows
  let A0←actualIntrinsicHeaderAssignedBuildJan02 DG SC rowsH.1 actualOwners rawOwn rowsH.2 W0 labels
  pure ⟨rowsH.1,rowsH.2,A0⟩

section ReferenceTransport
variable (Wref:ActualOldResolvedWick432 N M Read)
local notation "Oref"=>(actualOldResolvedOpen432 N M Wref).bank
local notation "Cref"=>(actualOldResolvedPair432 N M Wref).bank
local notation "Oactual"=>(actualOldResolvedOpen432 N M W0).bank
local notation "Cactual"=>(actualOldResolvedPair432 N M W0).bank
-- The genuine fixed original finite keep shape agreement
-- supplies these dependent path equivalences, not equality
-- of numeric W values. For the unchanged actual master
-- finite syntax the original primitive shape maps are refl.
variable (openIso:∀i o,Oref.Path i o≃Oactual.Path i o)
variable (pairIso:∀i j,Cref.Path i j≃Cactual.Path i j)
variable (fixedLabels:List (ActualExplicitAbsoluteSlotLabelJan02 Oref Cref))
local notation "Lactual"=>fixedLabels.map
  (actualIntrinsicAbsoluteLabelTransportJan02 Oref Oactual Cref Cactual openIso pairIso)

/-- Direct entry point from the immutable static finite W
atoms. The caller must use the genuine original common keep
shape maps, never a permutation inferred from coefficient
values. Fixed native endpoints and O/C signs remain literal. -/
def actualIntrinsicCanonicalHeaderAndAssignedFromReferenceJan02:
    Option (Σ rows:ActualRows,Σ H:Header rows,
      ActualIntrinsicHeaderAssignedDataJan02 DG SC rows actualOwners rawOwn H W0 Lactual):=
  actualIntrinsicCanonicalHeaderAndAssignedJan02 S V v cut Qcopy bits b priority d0 χ prior priorScalar
    lo hi ω commonKeep keepG keepLog keepRi keepJi keepRo keepJo meshes X3 X4 SclKeep stageCut Kall Tall
    staticRows Lactual

end ReferenceTransport

section ActualStaticPayload
variable {Payload:Type}[DecidableEq Payload]
variable (staticPayloads:List (KS×Payload))
local notation "rankActual"=>actualIntrinsicStaticDecodedRankJan02 DP (nat Base) (nat Rref) SP
  (fun j=>nat (RP j)) ownerCode (fun j i k=>iso j i k) (fun _ _=>Equiv.refl _)
  stageCut Kall Tall

/-- Same fixed physical dependent decoder for the immutable
guard, rare ordinal, mask and stored metadata payloads.
Each exact native key receives ONE static record, in the
same actual local order as Header.keys. -/
def actualIntrinsicCanonicalPayloadsNativeDecodeJan02:Option (List (KA×Payload)):=
  actualIntrinsicStaticKeyedPayloadDecodeJan02 DP (nat Base) (nat Rref) SP
    (fun j=>nat (RP j)) ownerCode (fun j i k=>iso j i k)
    (fun _ _=>Equiv.refl _) rankActual staticPayloads

variable (rows:ActualRows)(H:Header rows)

def actualIntrinsicCanonicalPayloadFromStaticJan02:=
  (actualIntrinsicCanonicalPayloadsNativeDecodeJan02 S V v cut Qcopy bits b priority d0 χ
    prior priorScalar lo hi ω keepG keepLog keepRi keepJi keepRo keepJo meshes X3 X4 SclKeep
    stageCut Kall Tall staticPayloads).bind
      (actualIntrinsicCanonicalPayloadBuildJan02 DG SC rows actualOwners rawOwn H)

end ActualStaticPayload

section ActualLocalGeometry
open XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap.ActualRepairInstructionOrbit851 XuGap.ActualRepairInstructionJoint948
variable {Nprev:ℕ+}{Q:Type}[DecidableEq Q]
local instance : NeZero Nprev.val:=⟨Nprev.ne_zero⟩
variable (oldShape:ActualExplicitPriorEmissionShapeJan02 Q E K Mark
  (ActualOldPhysicalRead432 Nprev.val N.val))
variable {I TagA TagB Pad:Type}
 [Fintype I][Nonempty I][DecidableEq I][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Pad][Fintype FrameOrder]
variable (sample:ActualOldReverseWholeRawSample432 M.val TagA TagB FrameOrder (Link N.val) Pad)
variable (T0:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (seam:actualCorrectedLiteralCopiedFieldSeamJan02 (step:=C.gaugeStep) C.cutF V)
variable (y:ℝ)(β:ℂ)(HF HC C0F C0C:ℕ)
variable (refF refC:(Fin 4→ℕ)→List (XuGap.ActualNativeFaceSelectorBall851.Index→SU2))
variable (radF radC:ℕ→ℝ)
variable (RF:ActualOldRHSRepairInstruction432 (n:=N.val))(RC:ActualOldRHSRepairInstruction432 (n:=M.val))
variable (KF KC:ℕ→ℕ)(etaF etaC:ℝ)
local notation "OuterLegal"=>actualIntrinsicLocalFixedOuterChartLegalJan02 S sample V T0 seam v b
  y β HF HC C0F C0C refF refC radF radC RF RC KF KC etaF etaC d0 χ
variable (regionLength regionPower regionAd regionBareDegree regionTailDegree:ℕ)
local notation "Label"=>ActualIntrinsicRegionWordJan02 (S:=RawSeed)
  (ActualIntrinsicRegionSignPathJan02 T) (ActualIntrinsicRegionGraphPathJan02 T prior)
variable (regionLabels:List Label)
variable (rows:ActualRows)(H:Header rows)(A0:Assigned rows H)
local notation "BK"=>actualIntrinsicDecodedBsetJan02 DG SC rows actualOwners rawOwn
local notation "KK"=>actualIntrinsicDecodedKsetJan02 DG SC rows
local notation "OO"=>actualIntrinsicDecodedOsetJan02 DG SC rows
local notation "mult"=>actualIntrinsicLocalMultiplicityJan02 DG SC (rows.map Prod.fst)
local notation "ownKeys"=>actualIntrinsicDecodedOwnerKeysJan02 DG SC rows
local notation "cs"=>fromFirst A0.value.firstMarks
local notation "bs"=>fromFirst A0.value.firstBasis
local notation "guardReads"=>actualIntrinsicLocalPriorReadAtJan02 DP SP mult BK KK OO oldShape H.keys cs bs
local notation "sourceLegal"=>actualIntrinsicLocalGeneratedSourceLegalJan02 DP SP mult BK KK OO oldShape
local notation "Wext"=>actualIntrinsicCanonicalWickMasterExternalJan02 S V v cut Qcopy bits
  b d0 χ prior ω commonKeep

/-- Direct original actual selected local region array and
whole-site source taken from the already decoded actual
native W/D/SL header. No external regionKey callback: its
type is the actual requested Bset. Guard reads are the
literal previous retained q emitter; per-key eligibility
is the original present-label membership; the outer domain
is the actual literal sample/T0/repair predicate. -/
def actualIntrinsicCanonicalGeometryFromHeaderJan02:=by
  classical
  let decoded:=actualIntrinsicCanonicalOwnedRegionWordsJan02 S V v cut Qcopy bits b priority ownKeys prior d0 χ
    regionLength regionPower regionAd regionBareDegree regionTailDegree regionLabels
  exact decoded.bind (fun regions=>
    if hC:actualIntrinsicHeaderComparisonPresentJan02 DG SC rows actualOwners rawOwn H W0 labels A0
      regions () then
      actualIntrinsicHeaderWholeSiteGeometryJan02 DG SC rows actualOwners rawOwn H W0 labels A0
        regions () Wext guardReads
        (OuterLegal∧actualIntrinsicPriorOutputOnlyJan02 oldShape)
        sourceLegal hC
    else none)

section DirectPriorPackets
local notation "BB"=>basisUnion A0.value.firstBasis
local notation "CC"=>A0.value.comparison
local notation "key"=>actualOldLaterInheritedThreeListKey432 BB CC
local notation "OP"=>(actualOldResolvedOpen432 N M W0).bank
local notation "CP"=>(actualOldResolvedPair432 N M W0).bank
variable (P:ActualExplicitWholeSiteAdmissionPacketJan02 (Owner:=ActualSelectedGasKey
    (actualOccupiedSelectedBank mult BK KK OO)) key OP CP
  (actualOldResolvedOpen432 N M W0).reads (actualOldResolvedPair432 N M W0).reads A0.value.assignment)
local notation "Key"=>ActualSelectedGasKey (actualOccupiedSelectedBank mult BK KK OO)
local notation "Copy"=>Σe:E,Fin(mult (.inl e))
local notation "Tree"=>S.tree
local notation "Act"=>ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites (b:ℝ) Tree
local notation "wMaster"=>actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites (b:ℝ) Tree
local notation "Packet"=>ActualOldCurrentReadPacket432 N.val M.val Act
variable (numF:(ActualOldRHSFiniteColorRecord432 (1000*HF)×ActualOldRHSFiniteMarkRecord432 (1000*HF))→ℕ)
variable (numC:(ActualOldRHSFiniteColorRecord432 (1000*HC)×ActualOldRHSFiniteMarkRecord432 (1000*HC))→ℕ)
local notation "xiF"=>actualSafeXiLinkCenters HF (actualMasterColorSet (1000*HF) numF)
local notation "xiC"=>actualSafeXiLinkCenters HC (actualMasterColorSet (1000*HC) numC)
local notation "cF"=>3*384*(1000*HF)
local notation "cC"=>3*384*(1000*HC)
variable (priorQSupport:Q→Finset (Site N.val))(priorEAnchor:E→Site N.val)
variable (KPacking:ActualExplicitOriginalPackingJan02 N K)(CE:ℝ)
local notation "priorE"=>actualIntrinsicLocalGroupedESupportJan02 oldShape priorQSupport
local notation "ESupport"=>fun e:Copy=>priorE e.1
local notation "intrinsicRaw"=>fun (_:Key)=> (∅:Finset (Link N.val))
local notation "geomReads"=>actualIntrinsicLocalGeometryReadsJan02 DG SC mult BK KK OO W0 A0.value P
local notation "orbitReads"=>actualIntrinsicLocalOrbitReadsJan02 DG SC mult BK KK OO W0 A0.value P
local notation "physicalSupport"=>fun k:Key=>match actualOldComponentInheritedRole432 DP SP mult BK KK OO k with
  | some (.inl e)=>ESupport e
  | some (.inr (.inr q))=>KPacking.original q
  | _=>∅
local notation "FullRaw"=>actualIntrinsicEFullRawJan02 DP SP mult BK KK OO H.keys RF C.forest
  guardReads geomReads physicalSupport intrinsicRaw
local notation "OrbitRaw"=>actualIntrinsicEOrbitRawJan02 DP SP mult BK KK OO H.keys RF C.forest
  guardReads geomReads orbitReads physicalSupport intrinsicRaw
local notation "KRaw"=>actualIntrinsicKFullRawJan02 DP SP mult BK KK OO H.keys RF C.forest
  guardReads geomReads physicalSupport intrinsicRaw
local notation "geom"=>actualIntrinsicLocalELiftFromOriginalJan02 DP SP mult BK KK OO H.keys cs bs
  C.gaugeStep.L (b:ℝ) y oldShape priorQSupport priorEAnchor geomReads
local notation "Rbase"=>actualIntrinsicLocalBaseRecipeJan02 DP SP mult BK KK OO H.keys C.gaugeStep.L
  sites (b:ℝ) Tree RF C.forest geomReads guardReads physicalSupport intrinsicRaw
  ESupport KPacking.original KPacking.flags KPacking.flagsSub
local notation "Rremote"=>actualIntrinsicLocalRemoteRosterJan02 DP SP mult BK KK OO H.keys C.gaugeStep.L
  (b:ℝ) Tree wMaster RF RC C.forest xiF xiC cF cC geomReads guardReads physicalSupport intrinsicRaw
  geom ESupport CE

-- These payloads are the exact per-key decoded immutable
-- records returned by CanonicalPayloadFromStatic (no
-- independent role/choice enumerator).
local notation "Guard"=>ActualExplicitLocalGuardTraceJan02 (Site N.val) (Link N.val)
local notation "Payload"=>Guard×Option (Bool×Option ℕ)×Option ℕ×
  (Finset (NativeSite M.val)×Finset (Link N.val))
variable (decodedPayloads:List (KA×Payload))
variable (payloadReceipt:ActualIntrinsicCanonicalPayloadReceiptJan02 DG SC rows actualOwners rawOwn H decodedPayloads)
local notation "payload"=>payloadReceipt.at
local notation "storedGuard"=>fun k=> (payload k).1
local notation "storedVariant"=>fun k=> (payload k).2.1

/-- Actual prior rare/guard resolution AFTER original
whole-site physical geometry is resolved. The prior base
and remote recipe are reconstructed from the original
same actual local header, prior q support, actual per-key
geometry/orbit source, selected active mask and original
repair/windows. No second geometry/remote callback. -/
def actualIntrinsicCanonicalPriorSelectionFromGeometryJan02:=
  actualIntrinsicCanonicalPriorGuardSelectionBuildJan02 DP SP mult BK KK OO
    C.gaugeStep.L sites (b:ℝ) Tree Rbase Rremote FullRaw OrbitRaw storedGuard storedVariant

variable (selection:ActualIntrinsicCanonicalPriorGuardSelectionJan02 DP SP mult BK KK OO C.gaugeStep.L
  sites (b:ℝ) Tree Rbase Rremote FullRaw OrbitRaw storedGuard storedVariant)
local notation "R0"=>explicitWholeSiteFullRemoteRosterJan02 (fun e:E=>mult (.inl e)) Tree Rremote FullRaw
local notation "remote" e=>actualOldWholeSiteCompleteRemote432 C.gaugeStep.L sites (b:ℝ) Tree R0 e
local notation "args" e=>((FullRaw e).filter (fun a=>actualActiveLink sites C.gaugeStep.L (b:ℝ) Tree a=true)).toList
local notation "companion"=>fun e:Copy=>actualExplicitEAlternativeCompanionJan02
  (remote e) (args e).length (selection.choices e)

/-- Exact original prior mask query registry, regenerated
from the actual same FullRaw, OrbitRaw, KRaw and actual
CompleteRemote source. Compare all stored per-key masks;
do not add a free extra raw dependency. -/
def actualIntrinsicCanonicalPriorMaskQueriesExactJan02:Prop:=
  ∀k:Key,actualIntrinsicLocalPriorMaskQueryJan02 DP SP mult S sites (b:ℝ) BK KK OO
    Rremote FullRaw OrbitRaw KRaw k=(payload k).2.2.2

def actualIntrinsicCanonicalPriorPacketJan02(k:Key):Packet:=
  actualIntrinsicLocalCompletePriorPacketJan02 DP SP mult S V T0 v cut sites (b:ℝ) BK KK OO
    Rbase Rremote FullRaw OrbitRaw KRaw companion (fun _=>∅) k

def actualIntrinsicCanonicalPriorSupportJan02(k:Key):Finset (NativeSite M.val):=
  actualIntrinsicLocalCompletePriorSupportJan02 DP SP mult S sites (b:ℝ) BK KK OO X
    Rbase Rremote FullRaw OrbitRaw KRaw k

/-- Actual fixed local K compatibility is the original
selected support-disjoint and each stored flag covered
by a genuine originally sampled fine seed. No global
outside packing completion required here. -/
def actualIntrinsicCanonicalLocalKCompatibleJan02:Prop:=
  actualExplicitOriginalKCompatibleJan02 KPacking KK bits.fineYes

end DirectPriorPackets
end ActualLocalGeometry
end ActualLocalHeader
end
end Step17Source.Occupied.Marked
