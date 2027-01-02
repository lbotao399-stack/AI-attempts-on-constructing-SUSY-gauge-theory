import ActualOriginalFixedRHSReadJan02
import ActualCorrectedSymScalarLabelJan02
import ActualOriginalMeasuredSymmetricReadJan02
import ActualOriginalMeasuredSymmetricGraphJan02
import B7ActualOldChronologicalOneUsedRawGroupRareProvenanceRHSDirectSymCompleteSclRead432
import ActualOriginalImmutableFlatAgreementJan02
import ActualOriginalMaskedVariableScalarJan02

/-! Direct source on the same actual original reverse raw sample and one Used chart, source candidate pending native replay. -/
noncomputable section
namespace Step17Source.Occupied.OriginalCorrectedUsedNumericJan02
open Step17Source.Occupied.Marked
open Step17Source.Occupied.OriginalMaskedVariableWickJan02
open Step17Source.Occupied.OriginalMeasuredVariableGraphJan02
open Step17Source.Occupied.OriginalMeasuredSymmetricGraphJan02
open Step17Source.Occupied.OriginalMeasuredSymmetricReadJan02
open Step17Source.Occupied.OriginalCorrectedSymScalarLabelJan02
open Step17Source.Occupied.OriginalFixedRHSReadJan02
open Step17Source.Occupied.OriginalCorrectedFieldAgreementJan02
open Step17Source.Occupied.OriginalMaskedVariableScalarJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open XuGap.ActualCommonTreeGauge851 XuGap.ActualOriginalMaskFrozenCommonFineJan02
open OriginalActualCompletePathMatrix948
open Paper.ActualAuthorGeneratedExteriorRead432
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryFinite
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualRepairReferenceCell851
open scoped BigOperators Matrix
variable {N M:ℕ+}{J I Seed:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][Nonempty J][DecidableEq J][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable {TagA TagB Pad:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
open XuGap.ActualCompleteRepairTreeLiftSeamSource
variable (sample:ActualOldReverseWholeRawSample432 M.val TagA TagB FrameOrder (Link N.val) Pad)
variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
local notation "C" => S.source.measured.template.common
local notation "Tree" => actualOldMeasuredPhysicalTree432 S
variable (hForest:S.source.measured.template.common.forest=
  actualOldOuterSampleForest432 sample C.gaugeStep C.hNM)
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)
variable (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Act" => ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
variable (Sraw:Finset (Link N.val))(Zreads:Finset Act)

local notation "UF"=>actualOldOuterSampleFrozenField432 sample
variable (dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
variable (unused:Act→ℝ)(y:ℝ)(hy:0<y)
local notation "Used" => actualOldChronologicalComponentUsed432 S sites r Sraw Zreads
local notation "A" => actualOldChronologicalOneUsedChartTotal432 S V T v cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy
section Occupied
open XuGap.ActualRepairInstructionOrbit851 XuGap.ActualRepairInstructionJoint948
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
variable (HF HC C0F C0C:ℕ)
local notation "rF"=>1000*HF
local notation "rC"=>1000*HC
variable (auxColours:Colours (actualOldRHSCycleLenPair432 N.val M.val rF rC))
variable (auxMarks:ActualOldRHSAuxPair432 N.val M.val→PhysicalSignedTagGroup)
variable (auxFrames:ActualOldRHSFramePair432 N.val M.val→SU2)
variable (numberingF:(ActualOldRHSFiniteColorRecord432 rF×ActualOldRHSFiniteMarkRecord432 rF)→ℕ)
variable (numberingC:(ActualOldRHSFiniteColorRecord432 rC×ActualOldRHSFiniteMarkRecord432 rC)→ℕ)
variable (rankF rankC:Finset ℕ→ℕ)
variable (referenceNetF referenceNetC:(Fin 4→ℕ)→List (XuGap.ActualNativeFaceSelectorBall851.Index→SU2))
local notation "AF"=>DisplacementFields (n:=N.val) (384*rF)
local notation "AC"=>DisplacementFields (n:=M.val) (384*rC)
local notation "MF"=>ScaledMarks N.val PhysicalSignedTagGroup
local notation "MC"=>ScaledMarks M.val PhysicalSignedTagGroup
variable (geoF:∀a:AF,∀m:MF,0<instructionLaw (384*rF) (a,m)→
  ActualOldRHSCellGeometryReceipt432 HF C0F (actualOldRHSDecodedSiteColor432 HF numberingF a m) rankF)
variable (geoC:∀a:AC,∀m:MC,0<instructionLaw (384*rC) (a,m)→
  ActualOldRHSCellGeometryReceipt432 HC C0C (actualOldRHSDecodedSiteColor432 HC numberingC a m) rankC)
variable (sitesF:∀a:AF,∀m:MF,∀hp:0<instructionLaw (384*rF) (a,m),
  ∀P:actualOldRHSPhysicalCells432 HF (actualOldRHSDecodedSiteColor432 HF numberingF a m) rankF C0F,
    (actualOldRHSRectSites432 P.val).Nonempty)
variable (sitesC:∀a:AC,∀m:MC,∀hp:0<instructionLaw (384*rC) (a,m),
  ∀P:actualOldRHSPhysicalCells432 HC (actualOldRHSDecodedSiteColor432 HC numberingC a m) rankC C0C,
    (actualOldRHSRectSites432 P.val).Nonempty)
local notation "recordF"=>actualOldRHSInstructionFromPhysicalSample432 HF C0F numberingF rankF
  referenceNetF geoF sitesF
local notation "recordC"=>actualOldRHSInstructionFromPhysicalSample432 HC C0C numberingC rankC
  referenceNetC geoC sitesC
variable (capF capC:ℝ)(radiusF radiusC:ℕ→ℝ)
local notation "RF"=>recordF (actualOldRHSFineColors432 N.val M.val rF rC auxColours)
  (actualOldRHSFineMarks432 N.val M.val auxMarks)
local notation "RC"=>recordC (actualOldRHSCoarseColors432 N.val M.val rF rC auxColours)
  (actualOldRHSCoarseMarks432 N.val M.val auxMarks)
local notation "Vs" => fun z:Used→ℝ=>actualOldRHSRepairRecordValue432
  (A.rawNative z) (actualOldRHSFineFrame432 N.val M.val auxFrames) capF radiusF RF
local notation "Us" => actualOldRHSRepairRecordValue432
  V (actualOldRHSCoarseFrame432 N.val M.val auxFrames) capC radiusC RC
variable (d0:ℝ)(χ:ℝ→ℝ)
variable (readVs:(Paper.Lattice N×Fin 4)→List Read)
variable (ω:ℂ)



/-- The identical original auxiliary forest paths, not a second
local flow/tree choice. -/
def actualCorrectedCommonForest : CommonForest N.val :=
  ⟨C.forest.root,C.forest.route,C.forest.endpoint,C.forest.rootPath⟩

/-- Literal original native role tokens. The old read registry
keeps its raw physical closure for .incoming and .coarse,
and keeps the pre-original .column token in addition to the
exact newly registered required raw/replica read set. -/
local notation "raw" => (fun e:Link N.val=>([.raw e]:List Read))
local notation "repaired" => (fun e:Link N.val=>([.incoming e]:List Read))
local notation "coarse" => (fun e:Link M.val=>([.coarse e]:List Read))
local notation "incoming" => repaired
local notation "F0" => actualCorrectedCommonForest S
local notation "colRead" => (fun e:Link N.val=>
  [.column e] ++ rawColumnRead N M C.gaugeStep.L F0 raw coarse e)

/-- Assigned is the actual original fixed mask sector. Its
assignment decoder contains the original full predicate/read
packets before optional expansion. This exact binding may not
be omitted from the eventual source receipt. -/
variable (assigned:Finset (Link N.val))(assignment:Link N.val→List Read)

def actualCorrectedOriginalUsedBank (z:Used→ℝ):
    OneSiteStepBank N M Read :=
  actualMeasuredSymmetricMaskedBank S.source.measured
    (A.rawNative z) (Vs z) Us assigned F0 d0 χ
    raw repaired assignment colRead incoming coarse ω

local notation "B0" => actualCorrectedOriginalUsedBank sample S V T v cut sites r
  Sraw Zreads dchart cfrozen χfrozen unused y hy HF HC C0F C0C auxColours auxMarks
  auxFrames numberingF numberingC rankF rankC referenceNetF referenceNetC geoF geoC sitesF sitesC
  capF capC radiusF radiusC d0 χ ω assigned assignment

/-- True actual finite Wick selection from the corrected chart
at the original base z=0; no independently chosen selected bank. -/
variable (keep:ActualOldPrimitiveFiniteSelection432 N M (B0 0).wick)
local notation "agree" => fun z:Used→ℝ=>fixedRoleAgree (m:=M.val) RF C.forest
  (A.rawNative 0) (A.rawNative z)
/-- Literal physical registered raw/repair decoder equality inputs.
All symmetric path read transports are generated from these; the
coarse repaired field Us is fixed here on this actual one-Used chart. -/
local notation "hRaw" z => fun l h=>fixedRoleRawEq (m:=M.val) RF C.forest
  (A.rawNative 0) (A.rawNative z) l (h (.raw l) (by simp))
local notation "hRepair" z => fun l h=>fixedRoleIncomingEq (m:=M.val) RF C.forest
  (A.rawNative 0) (A.rawNative z) (actualOldRHSFineFrame432 N.val M.val auxFrames) capF radiusF l
  (h (.incoming l) (by simp))
local notation "hW" z => actualMeasuredSymmetricWickRead S.source.measured (A.rawNative 0) (A.rawNative z) (Vs 0) (Vs z) Us Us assigned F0 d0 χ
  raw repaired assignment colRead incoming coarse
  (fun e b hb=>List.mem_append_right _ hb) (hRaw z) (hRepair z) (hRepair z) (fun _ _=>rfl) ω

def actualCorrectedOriginalUsedResolvedBase:ActualOldResolvedWick432 N M Read :=
  resolveActualVariableBank N M C.gaugeStep.L C.cutF C.cutC (B0 0) keep

def actualCorrectedOriginalUsedResolved (z:Used→ℝ):ActualOldResolvedWick432 N M Read :=
  resolveActualVariableBankOnChart N M C.gaugeStep.L C.cutF C.cutC (hW z) keep


/-- Literal finite graph family of the exact corrected same Used
chart, retaining the selected base labels and original centered
author slot reindex. -/
local notation "hG" z => actualMeasuredSymmetricGraphRead S.source.measured (A.rawNative 0) (A.rawNative z) (Vs 0) (Vs z) Us Us assigned F0 d0 χ
  raw repaired assignment colRead incoming coarse
  (fun e b hb=>List.mem_append_right _ hb) (hRaw z) (hRepair z) (hRepair z) (fun _ _=>rfl) ω
variable (keepG:∀i j,Finset ((B0 0).graph.Path i j))

def actualCorrectedUsedGraphIdentity:
    ActualHeldPhysicalPathIdentity (fun z=>(B0 z).graph) 0 where
  shape z:=(hG z).shape
  lift z i j p:=((hG z).sameLift i j p).symm
  reads z i j p:=((hG z).sameReads i j p).symm
  weight z i j p:=((hG z).sameWeight i j p).symm

def actualCorrectedUsedGraphFamily:ActualHeldPathFamily (Used→ℝ) (Slot M) (Slot M):=
  actualPhysicalHeldFamily (fun z=>(B0 z).graph) 0
    ({shape:=fun z=>(hG z).shape,
      lift:=fun z i j p=>((hG z).sameLift i j p).symm,
      reads:=fun z i j p=>((hG z).sameReads i j p).symm,
      weight:=fun z i j p=>((hG z).sameWeight i j p).symm})
    (actualCoarseCenteredSlot C.cutC) (actualCoarseCenteredSlot C.cutC) keepG

/-- The genuine contour finite keep is transported by the
same exact actual contour shape. No label chosen on a new
independent chart. -/
local notation "hCL" z => actualMeasuredSymmetricContourRead S.source.measured (A.rawNative 0) (A.rawNative z) (Vs 0) (Vs z) Us Us assigned F0 d0 χ
  raw repaired assignment colRead incoming coarse
  (fun e b hb=>List.mem_append_right _ hb) (hRaw z) (hRepair z) (hRepair z) (fun _ _=>rfl) ω
variable (keepLog0:Finset (ActualPhysicalContourRootKey (B0 0).contour))

def actualCorrectedUsedContourKeyEquiv (z:Used→ℝ):
    ActualPhysicalContourRootKey (B0 0).contour≃
      ActualPhysicalContourRootKey (B0 z).contour :=
  Equiv.sigmaCongrRight (fun i=>(hCL z).atZero.shape i i)

def actualCorrectedUsedContourKeep (z:Used→ℝ):
    Finset (ActualPhysicalContourRootKey (B0 z).contour) :=
  selectedRootKeep (fun t=>(B0 t).contour) (0:Used→ℝ) agree (fun t=>hCL t) keepLog0 z

/-- Actual old incoming measured graph on corrected compatible
fine field, not X, for the same trial-wave flat contour shape. -/
local notation "g0" z => priorActualMeasuredStationary S.source.measured
  (maskFrozenFine C.gaugeStep.L Us (A.rawNative z) (Vs z) assigned F0 d0 χ)
  (correctedFineRead N M C.gaugeStep.L assigned F0 raw repaired assignment coarse)
local notation "flatCL" z=>ordinaryMaskedSymmetricTrialFlatContour N M C.gaugeStep
  C.spinHs C.spinStep assigned F0 C.cutF C.cutC C.η C.K C.a
  raw repaired assignment colRead coarse (g0 z) ω

local notation "pairCL" z => ordinaryMaskedSymmetricTrialFlatShape N M C.gaugeStep
  C.spinHs C.spinStep (A.rawNative z) (Vs z) Us assigned F0 d0 χ C.cutF C.cutC C.η C.K C.a
  raw repaired assignment colRead incoming coarse (g0 z)
  (outgoingActualMeasuredStationary S.source.measured Us coarse) ω

local notation "hFlatCL" z=>actualMeasuredSymmetricTrialFlatRead S.source.measured (A.rawNative 0) (A.rawNative z) (Vs 0) (Vs z) Us Us assigned F0 d0 χ
    raw repaired assignment colRead coarse (hRaw z) (hRepair z) (fun _ _=>rfl) ω
local notation "hPairCL" z=>actualMeasuredSymmetricTrialPairSquare S.source.measured (A.rawNative 0) (A.rawNative z) (Vs 0) (Vs z) Us Us assigned F0 d0 χ
    raw repaired assignment colRead incoming coarse (fun e b hb=>List.mem_append_right _ hb)
    (hRaw z) (hRepair z) (hRepair z) (fun _ _=>rfl) ω

local notation "m" => S.source.measured
variable (meshes:ActualFlagshipBareRectangleMeshFamily432 C.gaugeStep)
variable (X3:ActualClassicalC3CoverKey432 M×ActualStationaryHChannel→Finset (Paper.Lattice M))
variable (X4:ActualClassicalC4CoverKey432 M×ActualStationaryHChannel→Finset (Paper.Lattice M))
variable (keepS:Finset (ActualOldOutputSclKey432 M))
variable (weightS:ActualOldOutputSclKey432 M→ℝ)(hwS:∀k,0≤weightS k)
variable (keepRi:Finset (ActualFirstStationaryScalarRootKey m.incIn))
variable (keepJi:Finset (ActualFirstStationaryUnitRootKey N))
variable (keepRo:Finset (ActualFirstStationaryScalarRootKey m.incOut))
variable (keepJo:Finset (ActualFirstStationaryUnitRootKey M))
local notation "KLog" z=>selectedRootKeep (fun t=>(B0 t).contour) (0:Used→ℝ)
    agree (fun t=>hCL t) keepLog0 z

/-- Base scalar ledger at the same Used chart. This is NOT the complete
regional exponent: the direct consumer appends the separate actual
regional closed scalar bank before owner formation.
Actual finite scalar label family at the same Used chart.
Raw coarse Scl is the genuine fixed V word on this chart;
its physical coarse support is retained by corrected selected
pregraph registration separately, not confused with repaired Us. -/
def actualCorrectedUsedScalar (z:Used→ℝ):PathMatrix (Slot M) (Slot M) :=
  correctedPhysicalScalarBank S meshes V v X3 X4 keepS weightS hwS
    (A.rawNative z) (Vs z) Us assigned F0 d0 χ m.σin m.incIn m.Rin m.incOut m.Rout
    m.lo m.hi keepRi keepJi keepRo keepJo (B0 z).contour (flatCL z) (pairCL z) (KLog z)


local notation "Iin" z=>correctedIncomingParentBank C.gaugeStep.L (A.rawNative z) (Vs z) Us
  assigned F0 d0 χ C.cutF C.cutC C.gaugeHs m.σin m.incIn m.Rin C.a keepRi keepJi
local notation "Scl" =>correctedRawSclBank S meshes V v X3 X4 keepS weightS hwS
local notation "SL" z=>correctedPositiveScalarBank C.gaugeStep.L Us C.cutC
  (C.gaugeHs++[C.gaugeStep]) C.row.σout m.incOut m.Rout C.a m.lo m.hi
  keepRo keepJo (B0 z).contour (flatCL z) (pairCL z) (KLog z) (Iin z) Scl

def actualCorrectedUsedScalarReads (z:Used→ℝ)(i j:Slot M)
    (p:(SL z).Path i j):List Read :=
  correctedPositiveScalarReads C.gaugeStep.L Us C.cutC
    (C.gaugeHs++[C.gaugeStep]) C.row.σout m.incOut m.Rout C.a m.lo m.hi
    keepRo keepJo (B0 z).contour (flatCL z) (pairCL z) (KLog z) (Iin z) Scl
    (coarseReadOfOriginal M C.cutC coarse)
    (correctedIncomingParentReads C.gaugeStep.L (A.rawNative z) (Vs z) Us assigned F0 d0 χ
      C.cutF C.cutC C.gaugeHs m.σin m.incIn m.Rin C.a keepRi keepJi raw repaired assignment coarse)
    (correctedRawSclReads S meshes V v X3 X4 keepS weightS hwS (fun _=>[])) i j p

/-- The actual raw coarse Scl does not depend on this Used
completion (V is held); its complete physical raw support must
be registered separately before forming the component, as in
the original raw Scl support augmentation. -/
local notation "LShape" z i j => selectedLogShape (fun t=>(B0 t).contour) (fun t=>flatCL t) (0:Used→ℝ)
  agree (fun t=>hCL t) (fun t=>pairCL t) keepLog0 C.gaugeStep.L C.cutC m.lo m.hi z i j
local notation "sShape" z i j => (Equiv.sumCongr (Equiv.sumCongr
  (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)) (LShape z i j))
    (Equiv.refl _)) (Equiv.refl _):(SL 0).Path i j≃(SL z).Path i j)
def actualCorrectedScalarWeight (z:Used→ℝ)(i j:Slot M)
    (p:(SL 0).Path i j):
    (SL z).weight i j (sShape z i j p)=(SL 0).weight i j p := by
  rcases p with (((p|p)|p)|p)|p
  · rfl
  · rfl
  · exact selectedLogWeight (fun t=>(B0 t).contour) (fun t=>flatCL t) (0:Used→ℝ)
      agree (fun t=>hCL t) (fun t=>pairCL t) keepLog0 C.gaugeStep.L C.cutC m.lo m.hi z i j p
  · rfl
  · rfl


-- The matching scalar read equality is a mandatory physical label
-- receipt before the global component/Used registration, not implied
-- by sShape alone. The literal decoder is actualCorrectedUsedScalarReads.

def actualCorrectedUsedScalarFamily:ActualHeldPathFamily (Used→ℝ) (Slot M) (Slot M) where
  shape:=SL 0
  coeff z i j p:=(SL z).coef i j (sShape z i j p)

end Occupied
end Step17Source.Occupied.OriginalCorrectedUsedNumericJan02
end
#print axioms Step17Source.Occupied.OriginalCorrectedUsedNumericJan02.actualCorrectedCommonForest
#print axioms Step17Source.Occupied.OriginalCorrectedUsedNumericJan02.actualCorrectedOriginalUsedBank
#print axioms Step17Source.Occupied.OriginalCorrectedUsedNumericJan02.actualCorrectedOriginalUsedResolved

#print axioms Step17Source.Occupied.OriginalCorrectedUsedNumericJan02.actualCorrectedUsedGraphFamily
#print axioms Step17Source.Occupied.OriginalCorrectedUsedNumericJan02.actualCorrectedUsedScalar

#print axioms Step17Source.Occupied.OriginalCorrectedUsedNumericJan02.actualCorrectedUsedScalarReads
#print axioms Step17Source.Occupied.OriginalCorrectedUsedNumericJan02.actualCorrectedUsedScalarFamily
