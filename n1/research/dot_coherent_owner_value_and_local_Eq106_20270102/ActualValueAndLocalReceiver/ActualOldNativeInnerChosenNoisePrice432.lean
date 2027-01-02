import ActualOldNativeCanonicalHeldInstalledOwnerComplex432
import ActualOldNativeSignedOwnerAnchorIncidence432
import ActualOldNativeInstalledOwnerProfile432
import ActualOldNativeH200NearSeedInner432
import ActualOldNativeSignedNoiseRelativeChordCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualOwnerEnergyExponential851 XuGap.ActualSelectedEnergyRoster851 XuGap.ActualInnerUnionReserve851
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualNativeCurvatureChord851
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootSeedGeoNUnique20270102ChosenNoise : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedGeoMUnique20270102ChosenNoise : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedGeoMetricUnique20270102ChosenNoise : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance rootSeedGeoNonemptyUnique20270102ChosenNoise : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:PS M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:PS M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Qbar"=>rawPredictor432 G Ubar a β hδQ
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Bad:Finset Flag)
local notation "Seed"=>actualChosenSeeds Sf Sn Bad
variable (sites0:↥(actualChosenSeeds Sf Sn Bad)→Finset (NativeSite M.val))
variable (tag:PS M.val→FrameOrder)(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A0"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites0 r tree
local instance rootSeedGeoActUnique20270102ChosenNoise : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
variable (y:ℝ)(z:ActualOldOrdinaryActiveCol432 N M step.L sites0 r
  (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)
local notation "Uheld"=>actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites0 r A0 V UF (Real.sqrt y)⁻¹ z


local notation "Qheld"=>rawPredictor432 G Uheld a β hδQ
local notation "X"=>registeredOrdinaryInput S step row v Uheld Ubar V Qheld cut

local notation "D"=>actualOldNativeAllChannelMovingEnergy432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v cut Uheld
local notation "fine"=>actualOldNativeOwnerFineAnchor432 (N:=N) (M:=M) step.L
local notation "noise"=>actualOldNativeOwnerNoiseAnchor432 (M:=M)
local notation "coarse"=>actualOldNativeOwnerCoarseAnchor432 (M:=M)
local notation "compl"=>actualOldNativeOwnerComplementAnchor432 (M:=M)
local notation "affine"=>fun h b=>actualOldNativeAllChannelRowAnchor432 N M step.L (h,b)
local notation "w"=>fun (_:H)=>(1/384:ℝ)
local notation "selected"=>actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites0 r tag
local notation "current"=>actualOldNativeCanonicalHeldAffine432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
  a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen (Real.sqrt y)⁻¹ z
local notation "mean"=>actualOldNativeCanonicalMeanAffine432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
  a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "frozen"=>(Finset.univ:Finset (Link N.val)).filter fun e=>actualFrozenLink sites0 step.L r tree e=true
local notation "fsite"=>fun (e:Link N.val)=>nativeCenteredParent (m:=M.val) step.L e.1
variable (sg:ℂ)
local notation "DeTy"=>Link N.val
local notation "anchorsDe"=>actualOldNativeDetPhysicalAnchors432 (m:=M.val) step.L
local notation "Aflat"=>actualOldNativeSameTagEmptyFlatGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a β hδQ steps row v cut tag r dchart cfrozen χfrozen
local notation "detLog"=>actualOldNativeInstalledDetLocalExponent432 (N:=N) (M:=M) step.L sites0 r tree A0 Aflat
variable (χ rho:ℝ→ℝ)(δ Wth cchart:ℝ)
variable {Klabel:Type}(selectedK:Finset Klabel)(Xsupport:Klabel→Finset (PS N.val))
local notation "covered"=>actualOldNativeInputCovered432 selectedK Xsupport
local notation "bad"=>actualOldNativeFineBad432 Uheld v.t
local notation "active"=>actualActiveLink sites0 step.L r tree
local notation "rlink"=>actualOldNativeCanonicalHeldProfileRadius432 step hNM tag sites0 r A0 (Real.sqrt y)⁻¹ z

/-! The actual selected held owner factor, same literal seed sites
and signed physical face corner. A nearby strong original row must
be a chosen fine seed and force the H200 point into the actual inner union,
provided this same installed owner factor is nonzero. No global
sector nonzero or signed raw predictor recomputation. -/
local notation "Xh"=>actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut Uheld



theorem actualOldNativeInnerChosenNoisePrice432 (βc:ℂ)
    (hSites:sites0=generatedSeedSites Xbar step.L flag Sf Sn Bad)
    (o:originalFullSeedComponent851 sites0 r)(A:ActualInnerComponent sites0 r)
    (hA:A∈actualInnerOwnersOfFull sites0 r o)(hr:0≤r)
    (hW:0<Wth)(ht:0<v.t)(hχ:∀z,0≤z→z≤1→χ z=1)
    (hB:actualOldNativeCanonicalHeldInstalledOwnerComplex432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc o≠0)
    (h:H)(q:RegisteredBond M.val)(s0:Seed)
    (hs:s0∈actualInnerSeeds sites0 r A)
    (hval:s0.val = .inr (.inl (actualOldNativeAffineSignedStoredEquiv432 h q))):
    actualInnerMask sites0 r A (noise h q)=true ∧ Wth*v.t≤chord ((Xh h).noiseGroup q):=by
  classical
  let qphys:=actualOldNativeAffineSignedStoredEquiv432 (n:=M.val) h q
  let l:ActualOldNativeOwnerProfileKey432 (RegisteredFace N.val) (RegisteredBond M.val) N.val:=.inr (.inl qphys)
  let kind:ActualOldNativeOwnerProfileKey432 (RegisteredFace N.val) (RegisteredBond M.val) N.val→OriginalShortMandatoryKind851:=actualOldNativeOwnerProfileKind432
  let anchors:=actualOldNativeOwnerProfileAnchors432 X step.L covered active
  let Pr:=actualOldNativeOwnerProfileValue432 X χ rho δ Wth cchart Sf Sn covered bad active rlink
  have hc:=actualOldNativeAffineSignedStoredEndpoint432 h q
  change actualOldNativeAffineSignedSite432 h q.1∈({qphys.1,advance qphys.1 qphys.2}:Finset (PS M.val)) at hc
  have hIncident:noise h q∈physicalNoiseIncident Xbar qphys:=by
    change toNativeSite (actualOldNativeAffineSignedSite432 h q.1)∈
      ({toNativeSite qphys.1,toNativeSite (advance qphys.1 qphys.2)}:Finset (NativeSite M.val))
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc ⊢
    rcases hc with he|he
    · exact Or.inl (congrArg toNativeSite he)
    · exact Or.inr (congrArg toNativeSite he)
  have hsA:actualInnerOwner sites0 r s0=A:=(Finset.mem_filter.mp hs).2
  have hz0:noise h q∈sites0 s0:=by
    rw [hSites]
    unfold generatedSeedSites
    rw [hval]
    exact hIncident
  have hx:actualInnerMask sites0 r A (noise h q)=true:=(actualInnerMaskMem sites0 r A _).mpr
    ⟨s0,hsA,noise h q,hz0,by rw [dist_self];positivity⟩
  have hquery:=actualOldNativeInnerNearbyMandatory432 sites0 r A hr o hA (noise h q) (noise h q)
    hx kind anchors l (show noise h q∈anchors l from hIncident) (by change _≤300*r-2*r;rw [dist_self];linarith)
  have hPr:=actualOldNativeInstalledOwnerProfileNonzero432 sites0 r o fine noise coarse compl affine D w
    selected current mean βc frozen fsite sg anchorsDe actualOldNativeReverseLikelihoodAnchors432 anchors kind
    detLog (actualOldNativeRawReverseLikelihoodKey432 G Uheld a β) Pr hB l hquery
  have hSn:qphys∈Sn:=by
    have hp:=s0.property
    rw [hval] at hp
    simpa [actualChosenSeeds] using hp
  have hl:largeProfile χ (Wth*v.t) (chord ((X).noiseGroup qphys))≠0:=by
    intro hzero
    apply hPr
    simp only [Pr,l,actualOldNativeOwnerProfileValue432,hSn,if_true]
    change ((largeProfile χ (Wth*v.t) (chord ((X).noiseGroup qphys)):ℝ):ℂ)=0
    exact_mod_cast hzero
  have htphys:=actualLargeProfileLower χ (Wth*v.t) _ (mul_pos hW ht) (Real.sqrt_nonneg _) hχ hl
  have hch:=actualOldNativeSignedNoiseRelativeChord432 V Qheld h q
  change chord ((Xh h).noiseGroup q)=chord ((X).noiseGroup qphys) at hch
  exact ⟨hx,htphys.trans (le_of_eq hch.symm)⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInnerChosenNoisePrice432
