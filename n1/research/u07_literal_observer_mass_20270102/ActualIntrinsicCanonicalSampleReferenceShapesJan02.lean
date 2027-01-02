import ActualIntrinsicCanonicalSampleResolvedKeepJan02
import ActualIntrinsicSampleReferenceLeafJan02

/-! Actual canonical pre-sector reference holder and exact
sample shape factory. Both holders use literal canonical master
definitions; the reference sector is fixed in the closure before
the outer sample is read. The only sampled gauge/repair source is
the actual canonical source. All native W/D/SL label maps are
computed, rather than passed to CompleteReferenceLeaf by hand.
Source-only, no claim of end-to-end native coimport. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.ExplicitSelectedScalarRootRebindJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
open Step17Source.Occupied.IntrinsicRegionalScalarKeyJan02
open XuGap XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualCommonTreeGauge851 XuGap.ActualOutputBadMagnitudeCoverage851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}{J TagA TagB Pad:Type}
 [Fintype J][Nonempty J][DecidableEq J]
 [Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
 [Fintype Pad][Fintype FrameOrder]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
local notation "PS"=>Paper.ActualAuthorGeneratedExteriorRead432.Slot M
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕NativeSite M.val)
variable [LinearOrder RawSeed][LinearOrder (Slot N.val)][LinearOrder (NativeSite M.val)]
variable (Sref:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
variable (sample:ActualOldReverseWholeRawSample432 M.val TagA TagB FrameOrder (Link N.val) Pad)
local notation "S"=>actualIntrinsicCanonicalSampleCarrierJan02 Sref sample
local notation "C"=>S.template.common
variable (prior:ExplicitGraphState N)(priorScalar:ExplicitMeasuredScalarState N)(lo hi:ℝ)
variable (V Qcopy Vref Qref:Config M.val)(v:ActualPhysicalRowScalars)(cut b:ℕ)
variable (bits bitsR:ActualIntrinsicSeedBitQueryJan02
  (F:=RegisteredFace N.val)(B:=RegisteredBond M.val)(Site:=NativeSite M.val))
variable (d0:ℝ)(χ:ℝ→ℝ)(ω:ℂ)
local notation "fcut"=>actualCenteredFineCut N C.gaugeStep.L C.cutF
local notation "Xref"=>actualExplicitCopiedInputQJan02 Sref.template Vref v cut Qref actualFirstIdentityChannel432
local notation "FR"=> (⟨Sref.template.common.forest.root,Sref.template.common.forest.route,
  Sref.template.common.forest.endpoint,Sref.template.common.forest.rootPath⟩:CommonForest N.val)
local notation "assignedR"=>actualIntrinsicAssignedFromPadJan02 Xref C.gaugeStep.L fcut b
  bitsR.fineYes bitsR.noiseYes (actualOutputBadSites Xref)
local notation "raw"=>fun e:Link N.val=>[ActualOldPhysicalRead432.raw e]
local notation "repair"=>fun e:Link N.val=>[ActualOldPhysicalRead432.incoming e]
local notation "coarse"=>fun e:Link M.val=>[ActualOldPhysicalRead432.coarse e]
local notation "assignR"=>actualIntrinsicAssignmentSiteReadsJan02 Xref C.gaugeStep.L fcut b
local notation "colR"=>fun e:Link N.val=>[ActualOldPhysicalRead432.column e]++
  rawColumnRead N M C.gaugeStep.L FR raw coarse e
local notation "BR"=>actualExplicitMeasuredMaskedBank Sref.template prior
  (fun _=>1) (fun _=>1) (fun _=>1) assignedR FR d0 χ raw repair assignR colR repair coarse ω
variable (K:ActualOldWickSiteCommonKeep432 BR.wick)
variable (KG:∀i j,Finset (BR.graph.Path i j))
variable (KL:Finset (ActualPhysicalContourRootKey BR.contour))
local notation "u"=>actualIntrinsicCanonicalSampleBankShapeJan02 Sref sample prior V Qcopy v cut b bits d0 χ ω
  assignedR FR raw repair assignR colR repair coarse
local notation "K'"=>actualIntrinsicCanonicalSampleCommonKeepJan02 Sref sample prior V Qcopy v cut b bits d0 χ ω
  assignedR FR raw repair assignR colR repair coarse K
local notation "KG'"=>actualIntrinsicCanonicalSampleGraphKeepJan02 Sref sample prior V Qcopy v cut b bits d0 χ ω
  assignedR FR raw repair assignR colR repair coarse KG
local notation "KL'"=>actualIntrinsicCanonicalSampleLogKeepJan02 Sref sample prior V Qcopy v cut b bits d0 χ ω
  assignedR FR raw repair assignR colR repair coarse KL
local notation "Wr"=>actualIntrinsicCanonicalWickMasterNativeJan02 Sref Vref v cut Qref bitsR b d0 χ prior ω K
local notation "Wa"=>actualIntrinsicCanonicalWickMasterNativeJan02 S V v cut Qcopy bits b d0 χ prior ω K'
local notation "Dr"=>actualIntrinsicCanonicalGraphMasterNativeJan02 Sref Vref v cut Qref bitsR b d0 χ prior ω KG
local notation "Da"=>actualIntrinsicCanonicalGraphMasterNativeJan02 S V v cut Qcopy bits b d0 χ prior ω KG'
local notation "w"=>actualIntrinsicCanonicalSampleResolvedWickShapeJan02 Sref sample prior V Qcopy v cut b bits d0 χ ω
  assignedR FR raw repair assignR colR repair coarse K

def actualIntrinsicCanonicalSampleOpenIsoJan02:
    ActualIntrinsicFiniteShapeIsoJan02 (actualOldResolvedOpen432 N M Wr).bank (actualOldResolvedOpen432 N M Wa).bank:=
  actualIntrinsicResolvedOpenShapeJan02 w
def actualIntrinsicCanonicalSamplePairIsoJan02:
    ActualIntrinsicFiniteShapeIsoJan02 (actualOldResolvedPair432 N M Wr).bank (actualOldResolvedPair432 N M Wa).bank:=
  actualIntrinsicResolvedPairShapeJan02 w

/-- Fixed graph source and exact same author/native cut. -/
def actualIntrinsicCanonicalSampleNativeGraphIsoJan02:
    ActualIntrinsicFiniteShapeIsoJan02 Dr.shape Da.shape:=
  fun i j=>actualIntrinsicResolvedGraphShapeJan02 u.graph KG
    (actualExplicitMasterAuthorCoarseEquivJan02 M C.cutC)
    (actualExplicitMasterAuthorCoarseEquivJan02 M C.cutC)
    (actualOldNativeAuthorCoarseSlot432 M C.cutC i)
    (actualOldNativeAuthorCoarseSlot432 M C.cutC j)

variable (keepRi:Finset (ScalarRootKey N))(keepJi:Finset (UnitRootKey N))
variable (keepRo:Finset (ScalarRootKey M))(keepJo:Finset (UnitRootKey M))
variable (meshes:ActualFlagshipBareRectangleMeshFamily432 C.gaugeStep)
variable (X3:ActualClassicalC3CoverKey432 M×ActualStationaryHChannel→Finset (Paper.Lattice M))
variable (X4:ActualClassicalC4CoverKey432 M×ActualStationaryHChannel→Finset (Paper.Lattice M))
variable (SclKeep:Finset (ActualOldOutputSclKey432 M))
local notation "BaseR"=>actualIntrinsicCanonicalScalarBaseMasterJan02 Sref Vref v cut Qref bitsR b d0 χ
  prior priorScalar lo hi ω KL keepRi keepJi keepRo keepJo meshes X3 X4 SclKeep
local notation "BaseA"=>actualIntrinsicCanonicalScalarBaseMasterJan02 S V v cut Qcopy bits b d0 χ
  prior priorScalar lo hi ω KL' keepRi keepJi keepRo keepJo meshes X3 X4 SclKeep
local notation "Rref"=>referenceParentShape priorScalar.raw keepRi keepJi C.a C.gaugeHs priorScalar.σ
  C.spinStep C.cutF C.cutC
local notation "nat" F=>actualFinitePathReindex432 F
  (actualOldNativeAuthorCoarseSlot432 M C.cutC) (actualOldNativeAuthorCoarseSlot432 M C.cutC)
local notation "Sr"=>intrinsicScalarShape (Seed:=RawSeed) (nat BaseR) (nat Rref)
local notation "Sa"=>intrinsicScalarShape (Seed:=RawSeed) (nat BaseA) (nat Rref)

/-- Actual original scalar branch labels: R/J, contour root
(through the already constructed actual lift iso), raw Scl,
previous I parent. The latter noncontour structural paths
have literally fixed keys/root; the field value is irrelevant
to these path types, not to their numerical value. -/
def actualIntrinsicCanonicalSampleBaseScalarIsoJan02:
    ActualIntrinsicFiniteShapeIsoJan02 BaseR BaseA:=by
  intro i j
  unfold actualIntrinsicCanonicalScalarBaseMasterJan02 explicitPositiveScalarBank
    actualStationaryPositiveScalarPath432 actualStationaryIoutPath432
  refine Equiv.sumCongr (Equiv.sumCongr (Equiv.sumCongr
    (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)) ?_) (Equiv.refl _)) (Equiv.refl _)
  apply actualIntrinsicResolvedLogShapeJan02
  exact u.contour

/-- Exact same original owner-set regional reference, and
base scalar shape on literal native parent slots. No
current primary rank is compared. -/
def actualIntrinsicCanonicalSampleNativeScalarIsoJan02:
    ActualIntrinsicFiniteShapeIsoJan02 Sr Sa:=
  actualIntrinsicReferenceScalarShapeJan02 (nat BaseR) (nat BaseA) (nat Rref) (nat Rref)
    (fun i j=>actualIntrinsicCanonicalSampleBaseScalarIsoJan02 Sref sample prior priorScalar lo hi
      V Qcopy Vref Qref v cut b bits bitsR d0 χ ω KL keepRi keepJi keepRo keepJo meshes X3 X4 SclKeep
      (actualOldNativeAuthorCoarseSlot432 M C.cutC i) (actualOldNativeAuthorCoarseSlot432 M C.cutC j))
    (fun _ _=>Equiv.refl _)

end
end Step17Source.Occupied.Marked
