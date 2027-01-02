import ActualIntrinsicReferenceMeasuredKeepJan02
import ActualIntrinsicReferenceResolvedWickJan02
import ActualIntrinsicReferenceResolvedPostJan02
import ActualExplicitOutputRawUnitSclJan02

/-! Direct canonical sampled structural master: derive actual
assigned pad, original raw/repair/column/held registries and
physical current forest from the same canonical owner bits and
sample carrier. The pre-sector reference has only its original
identity-filled measured master and immutable geometric keep.
No arbitrary current path-shape or keep callback. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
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
variable (Sref:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
variable (sample:ActualOldReverseWholeRawSample432 M.val TagA TagB FrameOrder (Link N.val) Pad)
local notation "S"=>actualIntrinsicCanonicalSampleCarrierJan02 Sref sample
local notation "C"=>S.template.common
variable (prior:ExplicitGraphState N)
variable (V Qcopy:Config M.val)(v:ActualPhysicalRowScalars)(cut b:ℕ)
variable (bits:ActualIntrinsicSeedBitQueryJan02
  (F:=RegisteredFace N.val)(B:=RegisteredBond M.val)(Site:=NativeSite M.val))
variable (d0:ℝ)(χ:ℝ→ℝ)(ω:ℂ)
local notation "fcut"=>actualCenteredFineCut N C.gaugeStep.L C.cutF
local notation "X"=>actualExplicitCopiedInputQJan02 S.template V v cut Qcopy actualFirstIdentityChannel432
local notation "F0"=>(⟨C.forest.root,C.forest.route,C.forest.endpoint,C.forest.rootPath⟩:CommonForest N.val)
local notation "assigned"=>actualIntrinsicAssignedFromPadJan02 X C.gaugeStep.L fcut b
  bits.fineYes bits.noiseYes (actualOutputBadSites X)
local notation "raw"=>fun e:Link N.val=>[ActualOldPhysicalRead432.raw e]
local notation "repair"=>fun e:Link N.val=>[ActualOldPhysicalRead432.incoming e]
local notation "coarse"=>fun e:Link M.val=>[ActualOldPhysicalRead432.coarse e]
local notation "assignment"=>actualIntrinsicAssignmentSiteReadsJan02 X C.gaugeStep.L fcut b
local notation "colRead"=>fun e:Link N.val=>[ActualOldPhysicalRead432.column e]++
  rawColumnRead N M C.gaugeStep.L F0 raw coarse e
local notation "BA"=>actualExplicitMeasuredMaskedBank S.template prior
  (fun _=>1) (fun _=>1) (fun _=>1) assigned F0 d0 χ raw repair assignment colRead repair coarse ω
variable (assignedR:Finset (Link N.val))(FR:CommonForest N.val)
variable (rawR repairR assignR colR incomingR:Link N.val→List Read)(coarseR:Link M.val→List Read)
local notation "BR"=>actualExplicitMeasuredMaskedBank Sref.template prior
  (fun _=>1) (fun _=>1) (fun _=>1) assignedR FR d0 χ rawR repairR assignR colR incomingR coarseR ω

def actualIntrinsicCanonicalSampleBankShapeJan02:ActualIntrinsicReferenceBankLiftIsoJan02 BR BA:=
  actualIntrinsicReferenceMeasuredBankLiftIsoJan02 Sref sample prior
    (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1)
    assignedR assigned FR F0 d0 χ rawR repairR assignR colR incomingR coarseR
    raw repair assignment colRead repair coarse ω

variable (K:ActualOldWickSiteCommonKeep432 BR.wick)
variable (KG:∀i j,Finset (BR.graph.Path i j))
variable (KL:Finset (ActualPhysicalContourRootKey BR.contour))
local notation "u"=>actualIntrinsicCanonicalSampleBankShapeJan02 Sref sample prior V Qcopy v cut b bits d0 χ ω
  assignedR FR rawR repairR assignR colR incomingR coarseR
def actualIntrinsicCanonicalSampleCommonKeepJan02:ActualOldWickSiteCommonKeep432 BA.wick:=
  actualIntrinsicReferenceWickKeepJan02 u K

def actualIntrinsicCanonicalSampleGraphKeepJan02:∀i j,Finset (BA.graph.Path i j):=
  actualIntrinsicReferenceGraphKeepJan02 u KG

def actualIntrinsicCanonicalSampleLogKeepJan02:Finset (ActualPhysicalContourRootKey BA.contour):=
  actualIntrinsicReferenceContourKeepJan02 u KL

local notation "eR"=>actualExplicitMeasuredMaskedWickExternalJan02 Sref.template prior
  (fun _=>1) (fun _=>1) (fun _=>1) assignedR FR d0 χ rawR repairR assignR colR incomingR coarseR ω
local notation "eA"=>actualExplicitMeasuredMaskedWickExternalJan02 S.template prior
  (fun _=>1) (fun _=>1) (fun _=>1) assigned F0 d0 χ raw repair assignment colRead repair coarse ω
local notation "K'"=>actualIntrinsicCanonicalSampleCommonKeepJan02 Sref sample prior V Qcopy v cut b bits d0 χ ω
  assignedR FR rawR repairR assignR colR incomingR coarseR K
local notation "WR"=>actualOldResolveWick432 N M C.spinStep.L C.cutF C.cutC BR.wick
  (actualOldWickSiteCommonSelection432 eR K)
local notation "WA"=>actualOldResolveWick432 N M C.spinStep.L C.cutF C.cutC BA.wick
  (actualOldWickSiteCommonSelection432 eA K')

def actualIntrinsicCanonicalSampleResolvedWickShapeJan02:
    ActualIntrinsicResolvedWickShapeJan02 WR WA:=
  actualIntrinsicResolvedWickShapeFromReferenceJan02 u.wick eR eA K
    C.spinStep.L C.cutF C.cutC

section Post
open Step17Source.Occupied.ExplicitSelectedScalarRootRebindJan02
open Paper.ActualAuthorGeneratedExteriorRead432
variable (meshes:ActualFlagshipBareRectangleMeshFamily432 Sref.template.common.gaugeStep)
variable (X3:ActualClassicalC3CoverKey432 M×ActualStationaryHChannel→Finset (Paper.Lattice M))
variable (X4:ActualClassicalC4CoverKey432 M×ActualStationaryHChannel→Finset (Paper.Lattice M))
variable (SclKeep:Finset (ActualOldOutputSclKey432 M))
variable (wR wA:ActualOldOutputSclKey432 M→ℝ)
variable (hR:∀k,0≤wR k)(hA:∀k,0≤wA k)

/-- Scl actual path roots depend on fixed gauge cut and true
classical prior+appended geometry, not the sampled forest.
The physical scalar values and weights are not deferred to
this identity, and may differ. -/
def actualIntrinsicSampleSclRootShapeJan02:
    ActualIntrinsicFiniteShapeIsoJan02
      (actualExplicitOutputSclSelectedPathJan02 Sref meshes V v X3 X4 SclKeep wR hR)
      (actualExplicitOutputSclSelectedPathJan02 S meshes V v X3 X4 SclKeep wA hA):=
  fun i j=>Equiv.refl _

variable (Rin:ActualStationaryScalarTensor N)
variable (keepRi:Finset (ScalarRootKey N))(keepJi:Finset (UnitRootKey N))
variable (σ:ℝ)(oldR oldA:Paper.GaugeField N)
local notation "Iin" U=>explicitScalarParentBank
  (explicitIBank Rin U keepRi keepJi C.cutF 1 C.a C.gaugeHs σ) C.spinStep C.cutF C.cutC

/-- Same old R/J key, same diagonal root and prescribed
physical parent. Own-field old/new copy does not alter the
finite inherited scalar parent path type. -/
def actualIntrinsicSampleIncomingScalarShapeJan02:
    ActualIntrinsicFiniteShapeIsoJan02 (Iin oldR) (Iin oldA):=
  fun _ _=>Equiv.refl _
end Post

end
end Step17Source.Occupied.Marked
