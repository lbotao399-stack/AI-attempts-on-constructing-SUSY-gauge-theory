import ActualIntrinsicCanonicalRegionFromKeepJan02
import ActualIntrinsicRegionRankCrossCanonicalJan02
import ActualIntrinsicStaticRegionalPostDecodeJan02

/-! Direct actual canonical regional scalar holder. The
same true full physical comparison region rank reconstructs
the original regional parent difference; its intrinsic key
erases only that rank in favor of the actual raw owner.
The original native coarse reindex is used at both endpoints.
The base R/J/Log/Scl/I bank is the original immutable
physical stage source (not produced by the inert grammar).
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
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

theorem actualIntrinsicCanonicalRegionRawNonemptyJan02(j:Rank):(rawOwner j).Nonempty:=by
  classical
  let o:=order.symm j
  obtain ⟨s,hs⟩:=actualCorrectedRegionSeedFiberNonemptyJan02 sites b
    (Finset.univ:Finset ↥A) stencil o
  exact ⟨s.val,Finset.mem_image.mpr ⟨s,hs,rfl⟩⟩

/-- Actual full region owner embedding into the fixed raw
potential region labels. No arbitrary rank injection. -/
def actualIntrinsicCanonicalRegionOwnerEmbeddingJan02:Rank↪OwnerKey RawSeed where
  toFun j:=⟨rawOwner j,actualIntrinsicCanonicalRegionRawNonemptyJan02 S V v cut Qcopy bits b priority j⟩
  inj' := by
    intro j k h
    let o:=order.symm j
    let p:=order.symm k
    have hraw:actualIntrinsicFullOwnerFiberRawJan02 X C.gaugeStep.L b A o.val=
        actualIntrinsicFullOwnerFiberRawJan02 X C.gaugeStep.L b A p.val:=congrArg Subtype.val h
    have hm:=actualIntrinsicActualRegionMinRawReplayJan02 X C.gaugeStep.L fcut b A A o p hraw
    exact order.symm.injective
      ((actualIntrinsicActualRegionMinRawInjectiveJan02 X C.gaugeStep.L fcut b A) hm)

local notation "ownerCode"=>actualIntrinsicCanonicalRegionOwnerEmbeddingJan02 S V v cut Qcopy bits b priority
variable (Rin:ActualStationaryScalarTensor N)
variable (keepR:Finset (ScalarRootKey N))(keepJ:Finset (UnitRootKey N))(σ:ℝ)
local notation "RP" j=>regionalParentDifference Rin keepR keepJ C.a C.gaugeHs σ C.spinStep
  C.cutF C.cutC Fm Vm regionOf j
local notation "Rref"=>referenceParentShape Rin keepR keepJ C.a C.gaugeHs σ C.spinStep C.cutF C.cutC
local notation "SLreg"=>regionalClosedScalarBank Rin keepR keepJ C.a C.gaugeHs σ C.spinStep
  C.cutF C.cutC Fm Vm regionOf
variable (Base:PathMatrix PS PS)(baseRead:ActualPathReadRegistry432 Base Read)
local notation "SL"=>addPath Base SLreg

/-- Literal canonical structural bank at actual original
coarse cut. Coefficients on Unit are not used as physical
values when forming a local original Gaussian integrand. -/
def actualIntrinsicCanonicalScalarMasterNativeJan02:ActualHeldPathFamily Unit NS NS:=
  actualOldNativeCoarseHeldPath432 M C.cutC
    ({shape:=SL,coeff:=fun (_:Unit) i j p=>SL.coef i j p}:ActualHeldPathFamily Unit PS PS)

def actualIntrinsicCanonicalScalarMasterReadsJan02:
    ActualPathReadRegistry432
      (actualIntrinsicCanonicalScalarMasterNativeJan02 S V v cut Qcopy bits b priority d0 χ Rin keepR keepJ σ Base).shape Read:=
  actualOldNativeCoarseHeldReads432 M C.cutC
    ({shape:=SL,coeff:=fun (_:Unit) i j p=>SL.coef i j p}:ActualHeldPathFamily Unit PS PS)
    (fun i j p=>match p with
      | .inl p=>baseRead i j p
      | .inr p=>regionalClosedScalarReads Rin keepR keepJ C.a C.gaugeHs σ C.spinStep
          C.cutF C.cutC Fm Vm regionOf rF rVs query i j p)

/-- The native direct shape inverse uses the same original
regional parent path at the actual reconstructed full rank.
The original author/native cut map is the same for base,
regional parent, and the full actual scalar bank. -/
local notation "nat" F=>actualFinitePathReindex432 F
  (actualOldNativeAuthorCoarseSlot432 M C.cutC) (actualOldNativeAuthorCoarseSlot432 M C.cutC)
local notation "iso" j i k=>actualParentShapeIso Rin keepR keepJ C.a C.gaugeHs σ C.spinStep
  C.cutF C.cutC Fm Vm regionOf j
  (actualOldNativeAuthorCoarseSlot432 M C.cutC i) (actualOldNativeAuthorCoarseSlot432 M C.cutC k)
local notation "Potential"=>intrinsicScalarShape (Seed:=RawSeed) (nat Base) (nat Rref)

/-- Actual native static scalar label decoded on the
canonical physical sector (including all true Bad).
Structural absence only if the genuine owner is missing.
No inert potential coefficient is evaluated. -/
def actualIntrinsicCanonicalScalarNativeDecodeJan02(i:NS)(p:Potential.Path i i):
    Option ((nat SL).Path i i):=
  actualIntrinsicScalarKeyDecodeJan02 (nat Base) (nat Rref) (nat SL)
    (fun j=>nat (RP j)) ownerCode (fun j i k=>iso j i k)
    (fun _ _=>Equiv.refl _) i p

def actualIntrinsicCanonicalScalarNativeEncodeJan02(i:NS)(p:(nat SL).Path i i):
    Potential.Path i i:=
  actualIntrinsicScalarKeyEncodeJan02 (nat Base) (nat Rref) (nat SL)
    (fun j=>nat (RP j)) ownerCode (fun j i k=>iso j i k)
    (fun _ _=>Equiv.refl _) i p

theorem actualIntrinsicCanonicalScalarNativeRoundTripJan02(i:NS)(p:(nat SL).Path i i):
    actualIntrinsicCanonicalScalarNativeDecodeJan02 S V v cut Qcopy bits b priority d0 χ Rin keepR keepJ σ Base i
      (actualIntrinsicCanonicalScalarNativeEncodeJan02 S V v cut Qcopy bits b priority d0 χ
        Rin keepR keepJ σ Base i p)=some p:=
  actualIntrinsicScalarKeyDecodeEncodeJan02 (nat Base) (nat Rref) (nat SL)
    (fun j=>nat (RP j)) ownerCode (fun j i k=>iso j i k)
    (fun _ _=>Equiv.refl _) i p

end
end Step17Source.Occupied.Marked
