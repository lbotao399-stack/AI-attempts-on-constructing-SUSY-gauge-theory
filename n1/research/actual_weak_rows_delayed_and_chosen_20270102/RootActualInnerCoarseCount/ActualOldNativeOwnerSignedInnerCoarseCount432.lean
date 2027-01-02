import ActualOldNativeCanonicalHeldInstalledOwnerComplex432
import ActualOldNativeSignedOwnerAnchorIncidence432
import ActualOldNativeInstalledOwnerProfile432
import ActualOldNativeStrongFineAtInner432
import ActualOldNativeUnaffectedAnchor432
import OriginalActualOwnerAnchorCount851
import ActualOldNativeMandatoryProfileAnchorDiameter432
import ActualOldNativeSignedNoiseRelativeChordCore432
import ActualOldNativeStrongNoiseAtInner432
import ActualOldNativeSignedPhysicalBoxDistance432
import OriginalActualAffectedCoarseBoxPrice851
import OriginalActualAffectedNativeCoarseSource851
import ActualOldNativeSignedParentMetric432
import ActualOldNativeWeakCutSupport432
import OriginalActualCompleteFineReserve851
import OriginalActualNativeSelectorCut851
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualCompleteFineReserve851 XuGap.ActualFailedSelectorWitnessPrice851 XuGap.ActualNativeSelectorCut851 XuGap.ActualOwnerEnergyBinding851
open XuGap.ActualAffectedCoarseBoxPrice851 XuGap.ActualVeryLargeSeedPrice851 XuGap.ActualAffectedNativeCoarseSource851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootSeedGeoNUnique20270102InnerCoarseCount : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedGeoMUnique20270102InnerCoarseCount : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedGeoMetricUnique20270102InnerCoarseCount : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance rootSeedGeoNonemptyUnique20270102InnerCoarseCount : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local instance rootSeedGeoActUnique20270102InnerCoarseCount : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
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
be a chosen fine seed in the same actual 20r inner component,
provided this same installed owner factor is nonzero. No global
sector nonzero or signed raw predictor recomputation. -/
local notation "Xh"=>actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut Uheld


theorem actualOldNativeOwnerSignedInnerCoarseCount432
    (hSites:sites0=generatedSeedSites Xbar step.L flag Sf Sn Bad)
    (A:ActualInnerComponent sites0 r)(hr:0≤r)(h:H):
    ((rawOwned (actualInnerMask sites0 r A) (coarse h)).card:ℝ)≤256*(1+(2*r+2))^4*((actualInnerSeeds sites0 r A).card:ℝ):=by
  classical
  let Ac:=rawOwned (actualInnerMask sites0 r A) (coarse h)
  let orient:=fun q:RegisteredFace M.val=>(orderedFaceAxis q.2 0,orderedFaceAxis q.2 1)
  have hinj:Function.Injective (fun q:RegisteredFace M.val=>(coarse h q,orient q)):=by
    intro p q he
    have hSite:actualOldNativeAffineSignedSite432 h p.1=actualOldNativeAffineSignedSite432 h q.1:=
      siteCoordInjective _ _ (fun j=>congr_fun (congrArg Prod.fst he) j)
    have hs:=congrArg (actualOldNativeAffineSignedSiteInv432 h) hSite
    have hs':p.1=q.1:=by simpa only [actualOldNativeAffineSignedSiteInvLeft432] using hs
    have ho:orient p=orient q:=congrArg Prod.snd he
    have hi:=congrArg Prod.fst ho
    have hj:=congrArg Prod.snd ho
    change orderedFaceAxis p.2 0=orderedFaceAxis q.2 0 at hi
    change orderedFaceAxis p.2 1=orderedFaceAxis q.2 1 at hj
    apply Prod.ext hs'
    apply Subtype.ext
    rw [actualOldNativeOrderedFaceAxes432 p.2,actualOldNativeOrderedFaceAxes432 q.2,hi,hj]
  let g:=generatedSeedAnchor Xbar step.L flag Sf Sn Bad
  have hNear:∀s,∀u∈sites0 s,dist (g s) u≤2:=by
    intro s u hu
    have hu':u∈generatedSeedSites Xbar step.L flag Sf Sn Bad s:=by rw [←hSites];exact hu
    change dist (generatedSeedAnchor Xbar step.L flag Sf Sn Bad s) u≤2
    rcases hs:s.val with p|l
    · simp only [generatedSeedAnchor,hs,Sum.elim_inl]
      exact actualOldNativeMandatoryFineRootDist432 Xbar step.L hNM p u (by simpa [generatedSeedSites,hs] using hu')
    · rcases l with b|x
      · simp only [generatedSeedAnchor,hs,Sum.elim_inr,Sum.elim_inl]
        exact (actualOldNativeMandatoryNoiseRootDist432 Xbar b u (by simpa [generatedSeedSites,hs] using hu')).trans (by norm_num)
      · have he:u=flag x:=by simpa [generatedSeedSites,hs] using hu'
        simp [generatedSeedAnchor,hs,he]
  apply XuGap.ActualOwnerAnchorCount851.actualAnchorOwnedCount (actualInnerSeeds sites0 r A) g Ac
    (coarse h) orient hinj (2*r+2) (by linarith)
  intro q hq
  obtain ⟨s,hs,u,hu,hd⟩:=(actualInnerMaskMem sites0 r A _).mp (Finset.mem_filter.mp hq).2
  refine ⟨s,by simpa [actualInnerSeeds] using hs,?_⟩
  have h1:=hNear s u hu
  change dist (g s) (coarse h q)≤2*r+2
  linarith [dist_triangle (g s) u (coarse h q),dist_comm u (coarse h q)]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerSignedInnerCoarseCount432
