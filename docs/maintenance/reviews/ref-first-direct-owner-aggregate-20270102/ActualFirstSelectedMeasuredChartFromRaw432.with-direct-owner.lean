import ActualFirstHeldOwnerValueRebind432
import ActualFirstSignedOrientedAnnularCount432
import ActualFirstInnerLivePrPrimitiveReserve432
import Step05ActualFirstRawTaggedRegisteredIdentityClosure432
import ActualFirstPhysicalShortOptional432
import ActualFirstPrLiteralRareRead432
import ActualFirstLikelihoodProjectedPatch432
import ActualFirstNativeEllOptionalRegistry432
import ActualFirstPhysicalPrExactOptional432
import Step05ActualFirstOptionalSelectedKeyReentry432
import ActualFirstTopDetPhysicalSelectedRole432
import ActualFirstGroupedEnergyRead432
import Step05ActualFirstRegularEnergySelectedScalarReentry432
import ActualFirstHeldDeterminantPhysicalBank432
import ActualFirstSelectedBranchDeterminant432
import ActualFirstSamePatchStrictCopiedBranch432
import Step05ActualFirstCompoundWindowsNativeReindex432
import Step05ActualFirstHeldRawTaggedPhysicalBank432
import Step05ActualFirstHeldMandatoryPhysicalGeometry432
import Step05ActualFirstHeldMandatoryPhysicalPrValues432
import Step05ActualFirstFrozenAffineMeanCovariance432
import Step05ActualFirstRawTaggedAllPhysicalIdentity432
import ActualFirstSeedSitesShapeAgreement432
import ActualFirstGeneratedOwnerSignedMagnitude432
import Step05ActualFirstTypedOwnerAncillaryAssembly432
import ActualFirstGeneratedOwnerPrimitiveNumerics432
import ActualFirstHeldAffineUnweighted432

/-! Source candidate actual acyclic physical caller. Fixed true copied
tagged input and structural selected endpoint roster are computed
before any measured local stationary table. The same rows, windows,
frozen vector and actual selected branch feed the native chart and
determinant. No global normalized-unit callback. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualInnerUnionMagnitude851
  XuGap.ActualInnerUnionReserve851 XuGap.ActualOutputBadMagnitudeCoverage851 XuGap.NativeSchwartz
  XuGap.ActualGeneratedOwnerModulus851 XuGap.ActualSeedOwnerCardinality851
  XuGap.ActualFirstAnnularPrimitive432 XuGap.ActualOwnerNativeAnchorAffineBind851
  XuGap.ActualCompulsoryOwnerFinal851 XuGap.ActualGeneratedOwnerData851
open scoped BigOperators
variable {N M:ℕ+}{P:Type}[Fintype P][Nonempty P][DecidableEq P]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "X" => Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
variable (W:Config M.val)
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=P))
local notation "Box" => Fin 4→Fin step.L
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→P×FrameOrder)
variable (member:Link M.val→TagB→P)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)
variable (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)
variable (v:ActualPhysicalRowScalars)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(rad:ℕ)

local notation "copy" => actualFirstCompoundNativeCopy432 step.L cutF cutN W
local notation "Uc" => actualNativeFieldToPaper (N*2) cutF copy

/-- Exact copied physical input before any measured row table:
actual raw tagged predictor at the genuine copied field. -/
def actualFirstTrueCopiedTaggedInput432 : H→X :=
  actualFirstRawTaggedAllChannelInput432 N M step.L step.J cutN cutF cutOut
    T step.hL hNM axialDecode member decode δF δQ Cn hard soft step v
    Uc Uc (actualNativeFieldToPaper M cutOut W) a b hδ rad

local notation "XC" => actualFirstTrueCopiedTaggedInput432 step hNM cutF cutN cutOut W T
  axialDecode member decode δF δQ Cn hard soft v a b hδ rad
variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset(NativeSite M.val))
local notation "Sites" => firstGeneratedSeedSites N M step.L cutF cutN XC actualFirstIdentityChannel432 id Sf Sn Bad
variable (r:ℝ)(tree:FineLink N→Bool)
local notation "I" => ActiveCol N M step.L Sites cutN r tree
local notation "R" => AffineSlot F B H

/-- Complete physical potential from the same shared raw table,
independent of its z fields. -/
def actualFirstTrueRawNoisePotential432 (h:H)(b:B):Finset(FineLink N):=
  let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM b
  (actualFirstReferenceNoisePotential432 N cutN D.rootL D.rootR D.lift step.L step.J D.axis).image
    (actualFirstSignedFineStoredAt432 N h (cutN+1))

local notation "PB" => actualFirstTrueRawNoisePotential432 step hNM cutN T

/-- Exactly all endpoint sites of structural selected noise parents,
computed BEFORE constructing measured small compact logs. The true
complete path and tag/negative footprints remain in PB/raw law. -/
def actualFirstTrueSelectedEndpointRoster432 (h:H):Finset(Site M.val):=by
  classical
  exact Finset.univ.filter fun y=>∃b:B,
    actualCompoundSelectedRow N M step.L Sites cutN r tree (PB h) b=true ∧
      (y=b.1 ∨ y=advance b.1 b.2)

local notation "Sel" => actualFirstTrueSelectedEndpointRoster432 step hNM cutF cutN cutOut W T
  axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree

theorem actualFirstTrueSelectedEndpoints432(h:H)(e:B)
    (he:actualCompoundSelectedRow N M step.L Sites cutN r tree (PB h) e=true):
    e.1∈Sel h ∧ advance e.1 e.2∈Sel h:=by
  classical
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,he,Or.inl rfl⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,he,Or.inr rfl⟩⟩

local notation "V" h => sourceConfig N cutN
  (Paper.fermionLinks (actualFirstReferenceUcopy432 N (cutN+1) Uc h))
local notation "root" y=>fineCenter step.L step.hL hNM y
variable (ε:ℝ)(hε:0≤ε)(hsmall:actualOldCompactWeakLogBound432 P ε<Real.pi)
variable (hWeak:∀h y,y∈Sel h→∀i j o,
  chord (actualOldOrderedCompactBasedPair432 (V h)
    (actualOrderedFrameTable (root y) T.lift (T.order y)) i j o)≤ε)

def actualFirstTrueSelectedMeasuredTable432 :
    ActualFirstProtectedReferenceTable432 N M (I:=P) step hNM cutN (cutN+1) Uc :=
  actualFirstSamePatchStrictMeasuredReference432 step hNM cutN (cutN+1) Uc T Sel ε hε hsmall hWeak

local notation "MT" => actualFirstTrueSelectedMeasuredTable432 step hNM cutF cutN cutOut W T
  axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree ε hε hsmall hWeak

/-- No circularity: measured table changes only z, not the actual
shared lift/root/axis used in the already selected potential. -/
theorem actualFirstTrueMeasuredPotentialEq432(h:H)(e:B):
    actualFirstSignedNoiseParentPotential432 N M (cutN+1)
      (actualFirstMeasuredReferencePotentialB432 N M MT) h e=PB h e:=by
  classical
  rfl

variable (UF:Config (N*2).val)(aCap:ℝ)(χ:ℝ→ℝ)
local notation "frozenVec" => actualFirstFrozenPhysicalVector432 N cutF UF copy aCap χ
local notation "radius" => Nat.floor ((step.L:ℝ)*r/5)
local notation "rows" => actualFirstSelectedBranchRows432 N M MT cutF rad Sites r tree frozenVec XC
local notation "windows" => compoundWindows N M step.L Sites cutN r tree radius
local notation "frozenMask" => fun e:Link (N*2).val=>
  actualCompoundFrozenLink N M step.L Sites cutN r tree (siteEquiv (N*2) cutF e.1,e.2)

def actualFirstTrueSelectedHeldChart432
    (used:Finset I)(unused:I→ℝ)(y:ℝ)(hy:0<y):ActualFirstHeldPhysicalCoordinates N I R:=
  actualFirstNativeHeldFromRegistered432 step.L cutF cutN W windows rows used UF frozenMask unused y hy

def actualFirstTrueSelectedHeldDeterminant432 {Z:Type}:
    ActualFirstHeldDeterminantInputs432 N M (Seed:=actualChosenSeeds Sf Sn Bad)(H:=H)(Z:=Z):=
  actualFirstSelectedBranchDeterminant432 N M MT hard soft v cutF cutOut (cutOut+1) rad
    Sites r radius tree frozenVec XC

/-- The selected determinant's actual original full Gram is exactly
the physical row/window bank used to construct the held chart.
No independent numerical Gram is used. -/
theorem actualFirstTrueSelectedHeldGram432 {Z:Type}(z:Z):
    actualFirstHeldSelectedDetGram432 N M step.L
      (actualFirstTrueSelectedHeldDeterminant432 step hNM cutF cutN cutOut W T
        axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree
        ε hε hsmall hWeak UF aCap χ (Z:=Z)) z=
    XuGap.ActualSelectedGramWindowBinding851.fullSelectedGram windows rows := rfl

variable (used:Finset I)(unused:I→ℝ)(y:ℝ)(hy:0<y)
local notation "A" => actualFirstTrueSelectedHeldChart432 step hNM cutF cutN cutOut W T
  axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree ε hε hsmall hWeak
  UF aCap χ used unused y hy
local notation "Z" => A.used→ℝ
local notation "D" => actualFirstTrueSelectedHeldDeterminant432 step hNM cutF cutN cutOut W T
  axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree ε hε hsmall hWeak UF aCap χ (Z:=Z)

/-- Actual same physical raw field from the chosen complete held
chart. Only selected coordinate reconstruction varies with z. -/
def actualFirstTrueSelectedRawInput432(z:Z):H→X:=
  actualFirstHeldRawTaggedInput432 A step.L step.J cutN cutOut T step.hL hNM
    axialDecode member decode δF δQ Cn hard soft step v W a b hδ rad z

local notation "Raw" => actualFirstTrueSelectedRawInput432 step hNM cutF cutN cutOut W T
  axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree
  ε hε hsmall hWeak UF aCap χ used unused y hy

theorem actualFirstTrueSelectedRawOutputSign432(z:Z)(h:H):
    (Raw z h).V=actualOldOrdinarySignedNativeField432 M cutOut
      (Raw z actualFirstIdentityChannel432).V h := by
  exact (actualFirstRawTaggedAllPhysicalIdentity432 N M step.L step.J cutN cutF cutOut T
    step.hL hNM axialDecode member decode δF δQ Cn hard soft step v (A.rawNative z)
    A.Ubar W a b hδ rad).2.1 h

theorem actualFirstTrueSelectedRawSites432(z:Z):
    Sites=firstGeneratedSeedSites N M step.L cutF cutN (Raw z)
      actualFirstIdentityChannel432 id Sf Sn Bad := by
  apply actualFirstSeedSitesShapeAgreement432
  · intro p; exact ⟨rfl,rfl,rfl⟩
  · intro p; exact ⟨rfl,rfl,rfl⟩
  · intro b; rfl
  · intro b; rfl

/-- The copied bank observed by this new held chart is precisely
the bank that formed its physical rows and selected determinant. -/
theorem actualFirstTrueSelectedCopySame432:
    actualFirstHeldCopiedTaggedInput432 A step.L step.J cutN cutOut T step.hL hNM
      axialDecode member decode δF δQ Cn hard soft step v W a b hδ rad=XC:=rfl

def actualFirstTrueSelectedMandatoryGeometry432 :=
  actualFirstHeldMandatoryPhysicalGeometry432 A step.L cutN cutOut XC Sf Sn Bad r tree
    (actualFirstSignedFineParentPotential432 N cutF (cutN+1) rad)
    (actualFirstSignedNoiseParentPotential432 N M (cutN+1)
      (actualFirstMeasuredReferencePotentialB432 N M MT))

local notation "G" => actualFirstTrueSelectedMandatoryGeometry432 step hNM cutF cutN cutOut W T
  axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree
  ε hε hsmall hWeak UF aCap χ used unused y hy

/-- Native count fields computed from the literal chosen sites and
actual frozen/determinant/tag anchors, rather than independent owner
size. The pressure values and their scheduled absorption remain the
actual numerical scalar suppliers. -/
theorem actualFirstTrueSelectedAncillaryCounts432
    (o:originalFullSeedComponent851 G.sites G.r)(hr:1≤r)(b0:ℕ)(hb:500*r≤(b0:ℝ)):
    ((generatedFrozenRows G.sites G.r o G.frozen G.fsite).card:ℝ)≤
      (actualFirstOwnerFineCountCost432 step.L b0:ℝ)*(nativeOwnerCount G.sites G.r o:ℝ) ∧
    ((generatedDetRows G.sites G.r o G.anchorsDe).card:ℝ)≤
      (actualFirstOwnerFineCountCost432 step.L b0:ℝ)*(nativeOwnerCount G.sites G.r o:ℝ) ∧
    ((generatedLikelihoodRows G.sites G.r o G.anchorsTag).card:ℝ)≤
      (actualFirstOwnerTagCountCost432 b0:ℝ)*(nativeOwnerCount G.sites G.r o:ℝ):=
  actualFirstTypedAncillaryCountFields432 N M step.L cutF cutN XC
    actualFirstIdentityChannel432 id Sf Sn Bad r o step.hL hNM hr b0 hb
    (actualFirstHeldFrozenPhysicalRoster432 A)

/-- The actual same-W signed magnitude, with the actual raw sites.
The prior same-sites theorem identifies these with the exact fixed
owner sites before any numerical comparison. -/
theorem actualFirstTrueSelectedRawMagnitude432
    (z:Z)(hr:1≤r)(hBad:Bad=actualOutputBadSites (Raw z actualFirstIdentityChannel432))
    (o:originalFullSeedComponent851
      (firstGeneratedSeedSites N M step.L cutF cutN (Raw z) actualFirstIdentityChannel432 id Sf Sn Bad) r)(h:H):
    ownedFlaggedMagnitude (Raw z h) (actualInnerUnionMask _ r o)
      (fun f=>actualOldSignedCoarseAnchor432 cutOut h f.1)=
    ownedFlaggedMagnitude (Raw z actualFirstIdentityChannel432) (actualInnerUnionMask _ r o)
      (fun f=>toNativeSite f.1):=by
  exact actualFirstGeneratedOwnerSignedMagnitude432 N M step.L cutF cutN cutOut
    (Raw z) Sf Sn Bad r hr o hBad (fun _ _=>⟨rfl,rfl,rfl⟩) (fun _=>rfl)
    (fun h=>actualFirstTrueSelectedRawOutputSign432 step hNM cutF cutN cutOut W T
      axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree
      ε hε hsmall hWeak UF aCap χ used unused y hy z h) h

variable {KL:Type}
variable (sg:ℂ)(selectedK:Finset KL)(originalSupport:KL→Finset(NativeSite(N*2).val))
variable (δ W0:ℝ)(chart haarExtension:Link (N*2).val→(Fin 3→ℝ)→ℝ)

/-- Exact original mandatory V0, including the physical regular
links from this same A, the actual raw tags, actual determinant,
and one frozen normalization. -/
def actualFirstTrueSelectedMandatoryValues432 :=
  actualFirstHeldMandatoryPhysicalPrValues432 A step.L step.J cutN cutOut T step.hL hNM
    axialDecode member decode δF δQ Cn hard soft step v W a b hδ rad D sg
    (actualFirstHeldRegularPhysicalRoster432 A) Sf Sn selectedK originalSupport χ δ W0 chart haarExtension

local notation "V0" => actualFirstTrueSelectedMandatoryValues432 step hNM cutF cutN cutOut W T
  axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree
  ε hε hsmall hWeak UF aCap χ used unused y hy sg selectedK originalSupport δ W0 chart haarExtension

variable (z:Z)(o:originalFullSeedComponent851 G.sites G.r)
local notation "m" => (nativeOwnerCount G.sites G.r o:ℝ)
local notation "inner" => actualInnerUnionMask G.sites G.r o
local notation "outer" => outerOwner inner (nativeFullH200Mask G.sites G.r o)
local notation "sf" => fun h f=>G.selected h (.inl (f,0,0))
local notation "sb" => fun h b=>G.selected h (.inr (b,0))

/-- All original physical first energy parent keys, including
currently zero values; one original separate positive mean per
physical affine row. No field-dependent keep. -/
abbrev ActualFirstTrueRegularEnergyKey432 :=
  ActualFirstRegularEnergyKey432 H F B C K

def actualFirstTrueRegularEnergyRoster432 :
    Finset (ActualFirstTrueRegularEnergyKey432 (N:=N) (M:=M)):=by
  classical exact Finset.univ

/-- The same literal whole-parent selection as mandatory G. -/
theorem actualFirstTrueRegularEnergySelected432:
    G.selected=actualFirstWholeParentSelected432 sf sb:=by
  funext h a
  rcases a with p|b <;> rfl

/-- Direct physical grouped value from the original mandatory
RAW/current/mean bank on this same constructed native chart. -/
def actualFirstTrueRegularEnergyValue432 (z0:Z)
    (k:ActualFirstTrueRegularEnergyKey432 (N:=N) (M:=M)):ℝ:=
  actualFirstRegularEnergyValue432 G V0 sf sb z0 k

/-- Complete signed physical raw/read + actual fixed own-window
mean closure from the SAME raw/copy table as G. The old owner
negative/priority/guard record belongs to this support as well. -/
def actualFirstTrueRegularEnergyRead432
    (k:ActualFirstTrueRegularEnergyKey432 (N:=N) (M:=M)):
    ActualFirstPhysicalEnergyRead432 N M:=
  actualFirstGroupedEnergyRead432 N M step cutF cutN cutOut rad v.t v.tc v.rsel
    (actualFirstSignedFineParentPotential432 N cutF (cutN+1) rad)
    (actualFirstMeasuredReferencePotentialB432 N M MT)
    G.sites r tree (Nat.floor ((step.L:ℝ)*r/5)) k

/-- The protected optional RAW exponent uses only genuine hard
moving regular U operands. Pure affine displacement and held
window/source metadata do not add a hard protector. Any extra
hard operand of the ORIGINAL guard is retained in guardHard.
The original short analytic branch has its own physical outer
profile; this raw worker does not manufacture that same-chart
identity or extend the protected Taylor germ to failed links. -/
def actualFirstTrueRegularEnergyProtectedRaw432
    (β:ℂ)(eligible:Z→ActualFirstTrueRegularEnergyKey432 (N:=N) (M:=M)→Prop)
    (guardHard:ActualFirstTrueRegularEnergyKey432 (N:=N) (M:=M)→Finset(FineLink N))
    (hold:FineLink N→Z→ℝ)(z0:Z)
    (k:ActualFirstTrueRegularEnergyKey432 (N:=N) (M:=M)):ℂ:=by
  classical
  let p:=actualFirstTrueRegularEnergyRead432 step hNM cutF cutN cutOut W T
    axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree
    ε hε hsmall hWeak UF aCap χ used unused y hy k
  let S:=(p.raw∪guardHard k).filter
    (actualCompoundActiveLink N M step.L G.sites cutN r tree)
  let q:=∏e∈S,hold e z0
  exact if eligible z0 k∧¬actualFirstRegularEnergyRequired432 G k then
    if q=0 then 0 else actualFirstOptionalExponentMayer432
      (β*(actualFirstRegularEnergyValue432 G V0 sf sb z0 k:ℂ)*(q:ℂ))
  else 0

/-- Exact existing plateau worker at the same complete raw and
affine physical table. No new independent optional choice. -/
def actualFirstTrueRegularEnergyPlateau432
    (β:ℂ)(eligible:ActualFirstTrueRegularEnergyKey432 (N:=N) (M:=M)→Prop)
    (z0:Z)(k:ActualFirstTrueRegularEnergyKey432 (N:=N) (M:=M)):ℂ:=
  actualFirstRegularEnergyMayer432 G V0 sf sb β eligible z0 k

/-- Original exact determinant required localPair query; the
ordered determinant tails remain optional even on H200. -/
def actualFirstTrueRequiredDetLocal432(e:FineLink N):Bool:=by
  classical exact decide (∃s,originalFullMandatoryNear851 G.sites G.r
    (fun _=>OriginalShortMandatoryKind851.pairedWindowLog) G.anchorsDe e s)

/-- Literal structural finite top/det keep before actual selected
variant choices. Original cover length/shape and tail reserve
remain actual source receipts, not numerical-zero filtering. -/
def actualFirstTrueTopDetKeep432 (coverDepth detDepth:ℕ):
    Finset (ActualFirstTopDetScalarKey432 N):=
  (actualTopC3StructuralKeep432 (N*2) coverDepth).disjSum
    ((actualTopC4StructuralKeep432 (N*2) coverDepth).disjSum
      (actualFirstDeterminantFiniteKeep432 N detDepth))

/-- Actual physical first RAW top C and held determinant on same
constructed A,D,G, raw row chosen directly from actual hard
constants. The topMID period family is doubled by exact raw
initializer; both Xzero supports are ORIGINAL zero-pivot-H
transformed own supports, moved with the true affine root.
No optional extra beta in determinant, no C charge on E again. -/
def actualFirstTrueTopDetPhysicalScalar432
    (topMID:ActualFlagshipWilsonTopFamily432)
    (X3zero:ActualClassicalC3CoverKey432(N*2)×ActualStationaryHChannel→Finset(Paper.Lattice (N*2)))
    (X4zero:ActualClassicalC4CoverKey432(N*2)×ActualStationaryHChannel→Finset(Paper.Lattice (N*2)))
    (βunit:ℂ)
    (eligible:Z→ActualFirstTopDetScalarKey432 N→Bool)
    (guardHard:ActualFirstTopDetScalarKey432 N→Finset(FineLink N))
    (hold:Z→FineLink N→ℝ)
    (z0:Z)(k:ActualFirstTopDetScalarKey432 N):ℂ:=
  actualFirstTopDetPhysicalSelectedScalar432 N M step.L cutN D
    (actualFirstRawTopRow432 hard soft.γ3) topMID
    (fun z=>actualNativeFieldToPaper (N*2) cutF (A.rawNative z))
    βunit v.t X3zero X4zero eligible guardHard
    ((actualFirstHeldRegularPhysicalRoster432 A).image
      (fun e=>(siteEquiv (N*2) cutF e.1,e.2))) hold
    (actualFirstTrueRequiredDetLocal432 step hNM cutF cutN cutOut W T
      axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree
      ε hε hsmall hWeak UF aCap χ used unused y hy) z0 k

/-- Concrete occupied optional S keys. Primary E is empty:
actual numbered E stays in Old. Native ell ordered columns use
explicit physical decoder, not opaque canonical alias. -/
abbrev ActualFirstTrueOptionalKey432 (regular:Finset (Link (N*2).val)) (Rcut:ℕ) :=
  ActualFirstTopDetScalarKey432 N ⊕
    (ActualFirstTrueRegularEnergyKey432 (N:=N)(M:=M) ⊕
      (ActualFirstNativeEllKey432 N M step Rcut ⊕
        ActualFirstOriginalPhysicalPr432 N F B regular))

local notation "Reg" => actualFirstHeldRegularPhysicalRoster432 A
local notation "Skey" => ActualFirstTrueOptionalKey432 step Reg

/-- Complete finite structural truncation before the actual
selected variant. The native ell labels keep both integer paths. -/
def actualFirstTrueOptionalKeep432 (coverDepth detDepth ellDepth Rcut:ℕ):
    Finset (Skey Rcut):=by
  classical
  exact (actualFirstTrueTopDetKeep432 (N:=N) coverDepth detDepth).disjSum
    ((actualFirstTrueRegularEnergyRoster432 (N:=N)(M:=M)).disjSum
      ((actualFirstNativeEllKeep432 N M step Rcut ellDepth).disjSum Finset.univ))

/-- Same full G,V0,A on all four branches. Raw protected
exponent for C/energy/ell; true Pr default and protected Haar
are distinct. For selected short analytic alternative use
its original outer-profile worker rather than this raw worker.
No new independent selection. -/
def actualFirstTrueOptionalRawValue432
    (topMID:ActualFlagshipWilsonTopFamily432)
    (X3zero:ActualClassicalC3CoverKey432 (N*2)×ActualStationaryHChannel→Finset (Paper.Lattice (N*2)))
    (X4zero:ActualClassicalC4CoverKey432 (N*2)×ActualStationaryHChannel→Finset (Paper.Lattice (N*2)))
    (βunit:ℂ)(Rcut:ℕ)
    (eligible:Z→Skey Rcut→Bool)
    (guardHard:(Skey Rcut)→Finset (FineLink N))
    (χhard:Link (N*2).val→(Fin 3→ℝ)→ℝ)
    (haarOuter:Link (N*2).val→(Fin 3→ℝ)→ℝ)
    (prHard:Z→ActualFirstOriginalPhysicalPr432 N F B Reg→ℂ)
    (z0:Z)(k:Skey Rcut):ℂ:=by
  classical
  let hold:=fun z e=>actualHeldBroadChartValue432 A.w A.rows (Real.sqrt A.y)⁻¹ χhard
    (actualHeldCompletion A.used z A.unused) ((siteEquiv (N*2) cutF).symm e.1,e.2)
  let qEligible:=fun x=>decide (actualOriginalQEligible432 selectedK originalSupport x)
  exact match k with
    | .inl p=>actualFirstTrueTopDetPhysicalScalar432 step hNM cutF cutN cutOut W T
        axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree
        ε hε hsmall hWeak UF aCap χ used unused y hy topMID X3zero X4zero
        βunit (fun z p=>eligible z (.inl p)) (fun p=>guardHard (.inl p)) hold z0 p
    | .inr (.inl p)=>actualFirstTrueRegularEnergyProtectedRaw432 step hNM cutF cutN cutOut W T
        axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree
        ε hε hsmall hWeak UF aCap χ used unused y hy sg selectedK originalSupport δ W0 chart haarExtension
        βunit (fun z p=>eligible z (.inr (.inl p))=true)
        (fun p=>guardHard (.inr (.inl p))) (fun e z=>hold z e) z0 p
    | .inr (.inr (.inl p))=>actualFirstNativeEllOptional432 N M step Rcut cutF cutN cutOut
        hard soft v A χhard W
        (fun p=>(guardHard (.inr (.inr (.inl p)))).image
          (fun e=>((siteEquiv (N*2) cutF).symm e.1,e.2)))
        (fun z p=>eligible z (.inr (.inr (.inl p)))) βunit z0 p
    | .inr (.inr (.inr p))=>actualFirstPhysicalPrExactOptional432 Reg G V0 A.w A.rows
        (Real.sqrt A.y)⁻¹ (fun z=>actualHeldCompletion A.used z A.unused)
        haarOuter Sf Sn qEligible (fun z p=>eligible z (.inr (.inr (.inr p)))) prHard z0 p

/-- The actual physical fine partition factor on same raw
Input in V0, before optional default expansion. -/
theorem actualFirstTrueDefaultProfile432 (z0:Z)(p:F)(hp:p∉Sf):
    V0.profile z0 (.inl p)=
      (smallProfile χ (δ*(Raw z0 actualFirstIdentityChannel432).t)
        (chord ((Raw z0 actualFirstIdentityChannel432).fineGroup p)):ℂ):=by
  simp [actualFirstTrueSelectedMandatoryValues432,
    actualFirstHeldMandatoryPhysicalPrValues432,actualFirstHeldMandatoryValues432,
    actualFirstHeldUsedOriginalPr432,actualFirstOriginalHeldPrValue432,
    actualFirstOriginalPrValue432,actualFirstRawDefaultValue432,hp,
    actualFirstHeldFullRawTaggedInput_used432,actualFirstTrueSelectedRawInput432]

/-- Complete physical projected predictor proof patch from
same copied structural input and exact first physical parents;
all its actual raw proof-fill faces are included before
asserting the minimizing-frame implication. -/
def actualFirstTrueLikelihoodIncidence432(p:F):Finset (NativeSite M.val):=
  actualFirstLikelihoodFineIncidence432 N M step.L cutF cutN XC actualFirstIdentityChannel432 p

/-- Original exact before-default H1 suppression on the one
same held chart. The actual geometric projected patch and
same V0 values are built here; hActualMin is the fixed local
raw weak-rectangle physical implication, not a second law
or optional likelihood value. -/
theorem actualFirstTrueIntactLikelihoodReplacement432 (z0:Z)(R0:ℝ)(hR:R0≤r)
    (hδt:0<δ*(Raw z0 actualFirstIdentityChannel432).t)
    (hχ:∀s,4≤s→χ s=0)
    (hActualMin:∀k:ActualReferenceTag M,
      (∀p∈actualFirstLikelihoodProofPatch432 G
          (actualFirstTrueLikelihoodIncidence432 step hNM cutF cutN cutOut W T
            axialDecode member decode δF δQ Cn hard soft v a b hδ rad) R0 k,
        chord ((Raw z0 actualFirstIdentityChannel432).fineGroup p)<
          2*(δ*(Raw z0 actualFirstIdentityChannel432).t))→V0.likelihood z0 k=1):
    actualFirstIntactFineProduct432 (actualFirstHeldRegularPhysicalRoster432 A) V0 z0*
      (∏k:ActualReferenceTag M,V0.likelihood z0 k)=
    actualFirstIntactFineProduct432 (actualFirstHeldRegularPhysicalRoster432 A) V0 z0*
      (∏k:ActualReferenceTag M,actualFirstLikelihoodRetained432 G V0 z0 k):=by
  let inc:=actualFirstTrueLikelihoodIncidence432 step hNM cutF cutN cutOut W T
    axialDecode member decode δF δQ Cn hard soft v a b hδ rad
  have hSeed:∀p∈Sf,∀y∈inc p,∃s,y∈G.sites s:=by
    intro p hp y hy
    exact actualFirstLikelihoodActualSeedIncidence432 N M step.L cutF cutN XC
      actualFirstIdentityChannel432 Sf Sn Bad p hp y hy
  exact actualFirstIntactPrSuppressLikelihood432 (actualFirstHeldRegularPhysicalRoster432 A) G V0
    Sf (Raw z0 actualFirstIdentityChannel432).t δ χ
    (fun z p=>chord ((Raw z actualFirstIdentityChannel432).fineGroup p))
    (actualFirstLikelihoodProofPatch432 G inc R0) z0 hδt (fun _=>Real.sqrt_nonneg _) hχ
    (fun p hp=>actualFirstTrueDefaultProfile432 step hNM cutF cutN cutOut W T
      axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree
      ε hε hsmall hWeak UF aCap χ used unused y hy sg selectedK originalSupport δ W0 chart haarExtension z0 p hp)
    (actualFirstLikelihoodPatchOutside432 G Sf inc R0 hR hSeed) hActualMin

/-- Original short-versus-raw mode comes from the exact
structural physical key/shape (not numeric zero). The
short worker evaluates full source protected outer profile
at physical coupling-grade parameter one, on actual chart. -/
def actualFirstTrueOptionalBaseValue432
    (topMID:ActualFlagshipWilsonTopFamily432)
    (X3zero:ActualClassicalC3CoverKey432 (N*2)×ActualStationaryHChannel→Finset (Paper.Lattice (N*2)))
    (X4zero:ActualClassicalC4CoverKey432 (N*2)×ActualStationaryHChannel→Finset (Paper.Lattice (N*2)))
    (βunit:ℂ)(Rcut:ℕ)
    (eligible:Z→Skey Rcut→Bool)
    (guardHard:(Skey Rcut)→Finset (FineLink N))
    (χhard:Link (N*2).val→(Fin 3→ℝ)→ℝ)
    (haarOuter:Link (N*2).val→(Fin 3→ℝ)→ℝ)
    (prHard:Z→ActualFirstOriginalPhysicalPr432 N F B Reg→ℂ)
    (shortMode:Skey Rcut→Bool)(outer:Z→Skey Rcut→ℝ)
    (z0:Z)(k:Skey Rcut):ℂ:=
  let raw:=fun (_:Unit)=>actualFirstTrueOptionalRawValue432 step hNM cutF cutN cutOut W T
    axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree
    ε hε hsmall hWeak UF aCap χ used unused y hy sg selectedK originalSupport δ W0 chart haarExtension
    topMID X3zero X4zero βunit Rcut eligible guardHard χhard haarOuter prHard z0 k
  if shortMode k then
    match k with
    | .inl (.inr (.inr (.windowTail ..)))=>raw ()
    | .inl (.inr (.inr (.covarianceTail ..)))=>raw ()
    | .inl p=>actualFirstTopDetShortOptional432 N M step.L cutN D
      (actualFirstRawTopRow432 hard soft.γ3) topMID
      (fun z=>actualNativeFieldToPaper (N*2) cutF (A.rawNative z)) βunit
      (fun z p=>eligible z (.inl p)) (fun z p=>outer z (.inl p))
      (actualFirstTrueRequiredDetLocal432 step hNM cutF cutN cutOut W T
        axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree
        ε hε hsmall hWeak UF aCap χ used unused y hy) z0 p
    | .inr (.inl p)=>actualFirstEnergyShortOptional432 G V0 sf sb βunit
      (fun z p=>eligible z (.inr (.inl p))) (fun z p=>outer z (.inr (.inl p))) z0 p
    | _=>raw ()
  else raw ()

local notation "af" => actualFirstHeldUnweightedFine432 A z
local notation "ab" => actualFirstHeldUnweightedNoise432 A z
local notation "mf" => actualFirstHeldUnweightedMeanFine432 A
local notation "mb" => actualFirstHeldUnweightedMeanNoise432 A
local notation "Mag" => ownedFlaggedMagnitude (Raw z actualFirstIdentityChannel432) inner
  (fun f=>toNativeSite f.1)
variable (ann:AnnularPrimitives (Raw z) outer G.fine G.noise G.coarse af ab G.w)
local notation "loss" => generatedAnnularLoss (Raw z) outer G.fine G.noise G.coarse af ab G.w ann

/-- Literal first owner certificate receiver at this actual constructed
held chart. The remaining input is the genuine local primitive
numeric source from actualFirstInnerLivePrPrimitiveReserve432 and
the actual scalar pressure/absorption estimates. Ancillary counts,
signed physical magnitude, actual rows and annular aggregation are
derived from the one constructed bank. -/
def actualFirstTrueSelectedOwnerNumerics432
    (β:ℂ)(c0 μ:ℝ)(hr:1≤r)(ht:0<v.t)(hc0:0≤c0)(hμ:0≤μ)(hMag:0≤Mag)
    (hBad:Bad=actualOutputBadSites (Raw z actualFirstIdentityChannel432))
    (hLocal:∀h A0,A0∈actualInnerOwnersOfFull G.sites G.r o→
      c0/8*(Raw z h).t^2*((actualInnerSeeds G.sites G.r A0).card:ℝ)+
        μ/8*(Raw z h).t*ownedFlaggedMagnitude (Raw z h) (actualInnerMask G.sites G.r A0) (G.coarse h)≤
      rawOwnedEnergy (actualInnerMask G.sites G.r A0) (G.fine h) (G.noise h)
        (G.coarse h) (G.compl h) (Raw z h).eval)
    (hAnnPaid:loss≤c0/32*v.t^2*m)
    (b0:ℕ)(hb:500*r≤(b0:ℝ))(g0 p0 h0:ℝ)
    (hg:0≤g0)(hp:0≤p0)(hh:0≤h0)
    (hsg:‖(V0.sg z)⁻¹‖≤Real.exp g0)
    (hdet:∀d∈generatedDetRows G.sites G.r o G.anchorsDe,(V0.detLog z d).re≤p0)
    (hfactor:∀l∈generatedProfileRows G.sites G.r o G.kindPr G.anchorsPr,‖V0.profile z l‖≤1)
    (hl0:∀l∈generatedLikelihoodRows G.sites G.r o G.anchorsTag,0≤V0.likelihood z l)
    (hl:∀l∈generatedLikelihoodRows G.sites G.r o G.anchorsTag,V0.likelihood z l≤Real.exp h0)
    (hAbsorb:(g0+p0)*(actualFirstOwnerFineCountCost432 step.L b0:ℝ)+
      h0*(actualFirstOwnerTagCountCost432 b0:ℝ)≤β.re*(c0/16)*v.t^2/2):
    GeneratedOwnerNumerics G.sites G.r o G.fine G.noise G.coarse G.compl G.affine
      (V0.rows z) G.w G.selected (V0.cur z) (V0.mean z) β
      G.frozen G.fsite (V0.sg z) G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr
      (V0.detLog z) (V0.likelihood z) (V0.profile z) (c0/16) v.t := by
  have hCount:=actualFirstTrueSelectedAncillaryCounts432 step hNM cutF cutN cutOut W T
    axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree
    ε hε hsmall hWeak UF aCap χ used unused y hy o hr b0 hb
  have hM:∀h,ownedFlaggedMagnitude (Raw z h) inner (G.coarse h)=Mag:=by
    intro h
    -- Raw sites and copied sites are definitionally the same registered roster.
    exact actualFirstTrueSelectedRawMagnitude432 step hNM cutF cutN cutOut W T
      axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree
      ε hε hsmall hWeak UF aCap χ used unused y hy z hr hBad o h
  have habs:g0*(actualFirstOwnerFineCountCost432 step.L b0:ℝ)+
      p0*(actualFirstOwnerFineCountCost432 step.L b0:ℝ)+
      h0*(actualFirstOwnerTagCountCost432 b0:ℝ)≤β.re*(c0/16)*v.t^2/2:=by
    linarith only [hAbsorb]
  have hc:∀h p,weightedPhysicalAffine (G.w h) (af h) (ab h) p=V0.cur z h p:=
    fun h p=>actualFirstHeldWeightedCurrent432 A z h p
  have hm:∀h p,weightedPhysicalAffine (G.w h) (mf h) (mb h) p=V0.mean z h p:=
    fun h p=>actualFirstHeldWeightedMean432 A h p
  have g:=actualFirstGeneratedOwnerPrimitiveNumerics432 G.sites G.r (by linarith:0≤G.r) o
    (Raw z) G.fine G.noise G.coarse G.compl G.w sf sb af mf ab mb β
    G.frozen G.fsite (V0.sg z) G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr
    (V0.detLog z) (V0.likelihood z) (V0.profile z) v.t c0 μ Mag ann ht hc0 hμ hMag
    (fun _=>rfl) hM hLocal hAnnPaid g0 p0 h0
    (actualFirstOwnerFineCountCost432 step.L b0:ℝ)
    (actualFirstOwnerFineCountCost432 step.L b0:ℝ)
    (actualFirstOwnerTagCountCost432 b0:ℝ)
    hg hp hh hsg hdet hfactor hl0 hl hCount.1 hCount.2.1 hCount.2.2 habs
  rw [show (fun h=>weightedPhysicalAffine (G.w h) (af h) (ab h))=V0.cur z from funext fun h=>funext (hc h),
      show (fun h=>weightedPhysicalAffine (G.w h) (mf h) (mb h))=V0.mean z from funext fun h=>funext (hm h)] at g
  exact g


/-- Actual selected input and literal full local owner live Pr
yield the inner-energy bound from the physical primitive
record, not a final hInner premise. The record's source obligations
are the concrete before-L contour, actual Box/owner and affected
loss bounds, never a supplied lower energy estimate. -/
theorem actualFirstTrueSelectedInnerDirect432
    (hr:1≤r)(c0 μ:ℝ)(ht:0<v.t)(hδp:0<δ)(hδt:2*δ≤1)(hW:0<W0)
    (hχ:∀q,4≤q→χ q=0)(hplateau:∀q,0≤q→q≤1→χ q=1)
    (hLive:∀l∈generatedProfileRows G.sites G.r o G.kindPr G.anchorsPr,V0.profile z l≠0)
    (h:H)(Ai:ActualInnerComponent G.sites G.r)
    (hAi:Ai∈actualInnerOwnersOfFull G.sites G.r o)
    (p:XuGap.ActualFirstLocalPrimitiveOwner432.LocalPrimitives (Raw z h)
      (rawOwned (actualInnerMask G.sites G.r Ai) (G.fine h))
      (rawOwned (actualInnerMask G.sites G.r Ai) (G.noise h))
      (rawOwned (actualInnerMask G.sites G.r Ai) (G.coarse h))
      (rawOwned (actualInnerMask G.sites G.r Ai) (G.compl h))
      (actualFirstInnerFlagSites432 N M step.L cutF cutN (Raw z) Sf Sn Bad r Ai) c0 μ)
    (hpδ:p.δf=δ)(hpW:p.W=W0):
    c0/8*(Raw z h).t^2*((actualInnerSeeds G.sites G.r Ai).card:ℝ)+
      μ/8*(Raw z h).t*ownedFlaggedMagnitude (Raw z h)
        (actualInnerMask G.sites G.r Ai) (G.coarse h)≤
      rawOwnedEnergy (actualInnerMask G.sites G.r Ai) (G.fine h) (G.noise h)
        (G.coarse h) (G.compl h) (Raw z h).eval :=by
  have hu:=actualFirstRawTaggedRegisteredIdentityClosure432 N M step.L step.J cutN cutF cutOut
    T step.hL hNM axialDecode member decode δF δQ Cn hard soft step v
    (A.rawNative z) A.Ubar W a b hδ rad
  have hv:=actualFirstRawTaggedAllPhysicalIdentity432 N M step.L step.J cutN cutF cutOut
    T step.hL hNM axialDecode member decode δF δQ Cn hard soft step v
    (A.rawNative z) A.Ubar W a b hδ rad
  have hs:=actualFirstRawTaggedAllChannelRegisteredShape432 N M step.L step.J cutN cutF cutOut
    T step.hL hNM axialDecode member decode δF δQ Cn hard soft step v
    (actualNativeFieldToPaper (N*2) cutF (A.rawNative z))
    (actualNativeFieldToPaper (N*2) cutF A.Ubar)
    (actualNativeFieldToPaper M cutOut W) a b hδ rad
  have hQ:∀e:B,(Raw z h).Q e=if h.2 e.2 then
      (Raw z actualFirstIdentityChannel432).Q (actualOldOrdinarySignedNativeStored432 cutOut h e)
      else ((Raw z actualFirstIdentityChannel432).Q (actualOldOrdinarySignedNativeStored432 cutOut h e))⁻¹:=by
    intro e
    rw [hv.2.2 h]
    simp [actualOldOrdinarySignedNativeField432,actualOldOrdinarySignedNativeStored432]
  -- The original actual raw/held shape gives the same sites,
  -- anchor kind and actual profile subbank definition. No invented Pr.
  have hF:∀f:F,f∈Sf→V0.profile z (.inl f)=
      (largeProfile χ (δ*(Raw z actualFirstIdentityChannel432).t)
        (chord ((Raw z actualFirstIdentityChannel432).fineGroup f)):ℂ):=by
    intro f hf
    simp [actualFirstTrueSelectedMandatoryValues432,actualFirstHeldMandatoryPhysicalPrValues432,
      actualFirstHeldMandatoryValues432,actualFirstHeldUsedOriginalPr432,
      actualFirstOriginalHeldPrValue432,actualFirstOriginalPrValue432,
      actualFirstHeldFullRawTaggedInput_used432,largeProfile,hf]
  have hB:∀e:B,e∈Sn→V0.profile z (.inr (.inl e))=
      (largeProfile χ (W0*(Raw z actualFirstIdentityChannel432).t)
        (chord ((Raw z actualFirstIdentityChannel432).noiseGroup e)):ℂ):=by
    intro e he
    simp [actualFirstTrueSelectedMandatoryValues432,actualFirstHeldMandatoryPhysicalPrValues432,
      actualFirstHeldMandatoryValues432,actualFirstHeldUsedOriginalPr432,
      actualFirstOriginalHeldPrValue432,actualFirstOriginalPrValue432,
      actualFirstHeldFullRawTaggedInput_used432,largeProfile,he]
  exact actualFirstInnerLivePrPrimitiveReserve432 N M step.L cutF cutN cutOut
    (Raw z) Sf Sn Bad r (by linarith) Ai o hAi h
    (actualFirstHeldRegularPhysicalRoster432 A) (V0.profile z) hLive χ δ W0
    hδp hδt hW ht hχ hs.1 hs.2.2 (hu.2.1 h) (hv.2.1 h) hQ (hu.2.2 h)
    hplateau hF hB c0 μ p hpδ hpW

/-- The actual owner compiler now consumes primitive local
geometry/numeric receipts and explicit original scalar delay.
It does not request either final hLocal or final hAnnPaid. -/
def actualFirstTrueSelectedOwnerNumericsDirect432
    (β:ℂ)(c0 μ:ℝ)(hr:1≤r)(ht:0<v.t)(hc0:0≤c0)(hμ:0≤μ)(hMag:0≤Mag)
    (hBad:Bad=actualOutputBadSites (Raw z actualFirstIdentityChannel432))
    (hδp:0<δ)(hδt:2*δ≤1)(hW:0<W0)
    (hχ:∀q,4≤q→χ q=0)(hplateau:∀q,0≤q→q≤1→χ q=1)
    (hLive:∀l∈generatedProfileRows G.sites G.r o G.kindPr G.anchorsPr,V0.profile z l≠0)
    (p:∀h:H,∀Ai:ActualInnerComponent G.sites G.r,
      Ai∈actualInnerOwnersOfFull G.sites G.r o→
      XuGap.ActualFirstLocalPrimitiveOwner432.LocalPrimitives (Raw z h)
        (rawOwned (actualInnerMask G.sites G.r Ai) (G.fine h))
        (rawOwned (actualInnerMask G.sites G.r Ai) (G.noise h))
        (rawOwned (actualInnerMask G.sites G.r Ai) (G.coarse h))
        (rawOwned (actualInnerMask G.sites G.r Ai) (G.compl h))
        (actualFirstInnerFlagSites432 N M step.L cutF cutN (Raw z) Sf Sn Bad r Ai) c0 μ)
    (hpδ:∀h Ai hAi,(p h Ai hAi).δf=δ)(hpW:∀h Ai hAi,(p h Ai hAi).W=W0)
    (cdc0 tc0 A0 E0 Vp0 M0 G0 tail Ccount:ℝ)
    (hcdc0:0≤cdc0)(htc0:0≤tc0)
    (hhcdc:∀h,(Raw z h).cdc=cdc0)(hhtc:∀h,(Raw z h).tc=tc0)
    (htail:0≤tail)(hA0:0≤A0)(hE0:0≤E0)(hV0:0≤Vp0)(hM0:0≤M0)(hG0:0≤G0)
    (hCount0:0≤Ccount)(hDm:0≤ann.Dm)(hDg:0≤ann.Dg)
    (hA':ann.A≤A0*v.t)(hE':ann.E≤E0*(r^2*v.t^2+tail))(hV':ann.V≤Vp0*v.t)
    (hM':ann.Dm≤M0*(r^2*v.t^2+tail))(hG':ann.Dg≤G0*(r*v.t+tail))(hTc:tc0≤2*v.t)
    (b1:ℕ)(hb1:500*r≤(b1:ℝ))
    (hCountF:((4*(2*b1+1)^4*((2*step.L)^4*16):ℕ):ℝ)≤Ccount*r^4)
    (hCountB:((4*(2*b1+1)^4*4:ℕ):ℝ)≤Ccount*r^4)
    (hCountC:((4*(2*b1+1)^4*16:ℕ):ℝ)≤Ccount*r^4)
    (hAffine:9*A0*E0*Ccount*r^4*(r^2*v.t^2+tail)≤((c0/8)/16)*v.t)
    (hQuartic:2*cdc0*Ccount*r^4*v.t^2≤(c0/8)/16)
    (hMismatch:6*Vp0*M0*Ccount*r^4*(r^2*v.t^2+tail)≤((c0/8)/16)*v.t)
    (hDefect:3*Vp0^2*G0*Ccount*r^4*(r*v.t+tail)≤(c0/8)/16)
    (b0:ℕ)(hb:500*r≤(b0:ℝ))(g0 p0 h0:ℝ)
    (hg:0≤g0)(hp:0≤p0)(hh:0≤h0)
    (hsg:‖(V0.sg z)⁻¹‖≤Real.exp g0)
    (hdet:∀d∈generatedDetRows G.sites G.r o G.anchorsDe,(V0.detLog z d).re≤p0)
    (hfactor:∀l∈generatedProfileRows G.sites G.r o G.kindPr G.anchorsPr,‖V0.profile z l‖≤1)
    (hl0:∀l∈generatedLikelihoodRows G.sites G.r o G.anchorsTag,0≤V0.likelihood z l)
    (hl:∀l∈generatedLikelihoodRows G.sites G.r o G.anchorsTag,V0.likelihood z l≤Real.exp h0)
    (hAbsorb:(g0+p0)*(actualFirstOwnerFineCountCost432 step.L b0:ℝ)+
      h0*(actualFirstOwnerTagCountCost432 b0:ℝ)≤β.re*(c0/16)*v.t^2/2):
    GeneratedOwnerNumerics G.sites G.r o G.fine G.noise G.coarse G.compl G.affine
      (V0.rows z) G.w G.selected (V0.cur z) (V0.mean z) β
      G.frozen G.fsite (V0.sg z) G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr
      (V0.detLog z) (V0.likelihood z) (V0.profile z) (c0/16) v.t := by
  have hLocal:∀h Ai,Ai∈actualInnerOwnersOfFull G.sites G.r o→
      c0/8*(Raw z h).t^2*((actualInnerSeeds G.sites G.r Ai).card:ℝ)+
        μ/8*(Raw z h).t*ownedFlaggedMagnitude (Raw z h) (actualInnerMask G.sites G.r Ai) (G.coarse h)≤
        rawOwnedEnergy (actualInnerMask G.sites G.r Ai) (G.fine h) (G.noise h)
          (G.coarse h) (G.compl h) (Raw z h).eval:=by
    intro h Ai hAi
    exact actualFirstTrueSelectedInnerDirect432 step hNM cutF cutN cutOut W T
      axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree
      ε hε hsmall hWeak UF aCap χ used unused y hy sg selectedK originalSupport δ W0 chart haarExtension z o
      hr c0 μ ht hδp hδt hW hχ hplateau hLive h Ai hAi (p h Ai hAi) (hpδ h Ai hAi) (hpW h Ai hAi)
  have hi:∀s,(G.sites s).card≤4:=
    actualFirstGeneratedSeedSitesCard432 N M step.L cutF cutN XC
      actualFirstIdentityChannel432 id Sf Sn Bad
  have hAnnPaid:loss≤c0/32*v.t^2*m:=
    actualFirstDirectSignedAnnularPaid432 N M step.L cutF cutN cutOut
      G.sites G.r o (Raw z) af ab ann step.hL hNM hr b1 hb1 hi
      v.t cdc0 tc0 c0 A0 E0 Vp0 M0 G0 tail Ccount ht.le hc0 hcdc0 htc0
      hhcdc hhtc htail hA0 hE0 hV0 hM0 hG0 hCount0 hDm hDg
      hA' hE' hV' hM' hG' hTc hCountF hCountB hCountC hAffine hQuartic hMismatch hDefect
  exact actualFirstTrueSelectedOwnerNumerics432 step hNM cutF cutN cutOut W T
      axialDecode member decode δF δQ Cn hard soft v a b hδ rad Sf Sn Bad r tree
      ε hε hsmall hWeak UF aCap χ used unused y hy sg selectedK originalSupport δ W0 chart haarExtension z o ann
      β c0 μ hr ht hc0 hμ hMag hBad hLocal hAnnPaid b0 hb g0 p0 h0 hg hp hh hsg hdet
      hfactor hl0 hl hAbsorb


/-- The same actual copied potential, determined before the
measured norm, is structurally zero in the original inner
owner. Only the true geometric radius proof is needed. -/
theorem actualFirstTrueSelectedNoInnerDirect432
    (r0:ℝ)(hr0:2*r≤10*r-r0)
    (hPotF:∀h f e,e∈actualFirstSignedFineParentPotential432 N cutF (cutN+1) rad h f→
      dist (G.fine h f) (compoundNativeParent N M step.L cutN e.1)≤r0)
    (hPotB:∀h b e,e∈actualFirstSignedNoiseParentPotential432 N M (cutN+1)
      (actualFirstMeasuredReferencePotentialB432 N M MT) h b→
      dist (G.noise h b) (compoundNativeParent N M step.L cutN e.1)≤r0):
    ∀owner h p,actualInnerUnionMask G.sites G.r owner (G.affine h p)=true→G.selected h p=false:=by
  exact actualFirstHeldOwnerGeometryNoInner432 A step.L step.J cutN cutOut T step.hL hNM
    axialDecode member decode δF δQ Cn hard soft step v W a b hδ rad
    Sf Sn Bad r r0 hr0 tree (actualFirstSignedFineParentPotential432 N cutF (cutN+1) rad)
    (actualFirstSignedNoiseParentPotential432 N M (cutN+1)
      (actualFirstMeasuredReferencePotentialB432 N M MT)) hPotF hPotB

end Step17Source.Occupied.HardTwo
