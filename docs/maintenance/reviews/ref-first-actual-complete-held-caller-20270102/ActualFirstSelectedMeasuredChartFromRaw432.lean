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
variable (cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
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

end Step17Source.Occupied.HardTwo
