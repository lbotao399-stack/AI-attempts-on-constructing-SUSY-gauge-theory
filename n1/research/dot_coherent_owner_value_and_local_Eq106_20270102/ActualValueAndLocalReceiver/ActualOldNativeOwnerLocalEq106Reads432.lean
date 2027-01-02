import ActualOldNativeH200StrongFineWide432
import ActualOldNativeH200StrongNoiseWide432
import ActualOldNativeOwnerLocalHeldCoordinate432
import ActualOldNativeOrderedPlaquetteChord432
import ActualOldNativeWeakPhysicalGeometry432
import ActualOldNativeCanonicalHeldInstalledOwnerComplex432
import ActualOldNativeSignedOwnerAnchorIncidence432
import ActualOldNativeInstalledOwnerProfile432
import ActualOldNativeH200NearSeedInnerWide432
import ActualOldNativeH200NearSeedInner432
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
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootSeedGeoNUnique20270102Eq106Local : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedGeoMUnique20270102Eq106Local : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedGeoMetricUnique20270102Eq106Local : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance rootSeedGeoNonemptyUnique20270102Eq106Local : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local instance rootSeedGeoActUnique20270102Eq106Local : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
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

private def actualOwnerEq106PositivePair432(i j:Fin 4)(h:i<j):HistTwo:=
  ⟨{i,j},Finset.card_pair (ne_of_lt h)⟩
private theorem actualOwnerEq106PositivePairAxes432(i j:Fin 4)(h:i<j):
    orderedFaceAxis (actualOwnerEq106PositivePair432 i j h) 0=i ∧
    orderedFaceAxis (actualOwnerEq106PositivePair432 i j h) 1=j:=by
  constructor
  · simp [orderedFaceAxis,actualOwnerEq106PositivePair432,Finset.min'_pair,min_eq_left h.le]
  · simp [orderedFaceAxis,actualOwnerEq106PositivePair432,Finset.max'_pair,max_eq_right h.le,
      show (1:Fin 2)≠0 by decide]

/-- Same actual owner, one H200 point outside the inner union.
The complete physical read roster E lies within B coarse units
of that point; each literal fine Eq(10.6) neighborhood has
additional centered-parent radius (D0+2)/L+1. The actual wide
strong fine/noise receipts and actual broad active profile
therefore give all three genuine local coordinate/fine/noise
hypotheses of the annular held plateau arc. All ordered axes
are included; no inference of real active log from compact exp.
No assertion that arbitrary remote frozen values are small. -/
theorem actualOldNativeOwnerLocalEq106Reads432 (βc:ℂ)
    (hSites:sites0=generatedSeedSites Xbar step.L flag Sf Sn Bad)
    (o:originalFullSeedComponent851 sites0 r)(hr:0≤r)
    (hδ:0<δ)(ht:0<v.t)(hδsmall:2*δ≤1)(hW:0<Wth)(hcchart:0<cchart)
    (hχ:∀s:ℝ,4≤s→χ s=0)
    (hB:actualOldNativeCanonicalHeldInstalledOwnerComplex432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc o≠0)
    (x:NativeSite M.val)(hx:nativeFullH200Mask sites0 r o x=true)
    (hOuter:actualInnerUnionMask sites0 r o x=false)
    (E:Finset (Link N.val))(B:ℝ)(D0:ℕ)
    (hE:∀e∈E,dist x (nativeCenteredParent (m:=M.val) step.L e.1)≤B)
    (hBudget:B+(((D0+2)/step.L+1:ℕ):ℝ)≤2*r):
    (∀e∈E,∀u:PS N.val,
      nativeSupDist (toNativeSite (fineCenter step.L step.hL hNM
        (physicalParent (m:=M.val) step.L e.1))) (toNativeSite u)≤D0+2→
      ∀i j:Fin 4,chord (plaquetteGroup Uheld u i j)≤v.t)∧
    (∀e∈E,
      let q:Link M.val:=(physicalParent (m:=M.val) step.L e.1,e.2)
      chord (V q*(Qheld q)⁻¹)≤2*Wth*v.t)∧
    (∀e∈E,∀c:Fin 3,|actualHeldCoordinate Win A0 (Real.sqrt y)⁻¹ z (e,c)|≤2*(cchart*v.t)):=by
  classical
  have hpa(u:PS N.val):toNativeSite (physicalParent (m:=M.val) step.L u)=nativeCenteredParent step.L u:=by
    funext j
    exact fromNativeSiteCoord _ j
  have hBsmall:B≤2*r:=by linarith only [hBudget,show 0≤(((D0+2)/step.L+1:ℕ):ℝ) by positivity]
  have hFineParent(e:Link N.val)(he:e∈E)(u:PS N.val)
      (hu:nativeSupDist (toNativeSite (fineCenter step.L step.hL hNM
        (physicalParent (m:=M.val) step.L e.1))) (toNativeSite u)≤D0+2):
      dist x (nativeCenteredParent (m:=M.val) step.L u)≤2*r:=by
    let v0:=fineCenter step.L step.hL hNM (physicalParent (m:=M.val) step.L e.1)
    have h0:=actualOldNativeWeakCenteredParentDist432 step hNM (D0+2) v0 u hu
    have hv0:nativeCenteredParent (m:=M.val) step.L v0=nativeCenteredParent step.L e.1:=by
      rw [←hpa,←hpa]
      unfold v0
      rw [fineCenterParent]
    rw [hv0] at h0
    refine (dist_triangle _ (nativeCenteredParent (m:=M.val) step.L e.1) _).trans ?_
    have hh:dist (nativeCenteredParent (m:=M.val) step.L e.1)
        (nativeCenteredParent step.L u)≤(((D0+2)/step.L+1:ℕ):ℝ):=by
      change (nativeSupDist _ _:ℝ)≤_
      exact_mod_cast h0
    exact (add_le_add (hE e he) hh).trans hBudget
  refine ⟨?_,?_,?_⟩
  · intro e he u hu
    apply actualOldNativeOrderedPlaquetteChord432 Uheld u v.t ht.le
    intro i j hij
    let f:RegisteredFace N.val:=(u,actualOwnerEq106PositivePair432 i j hij)
    have haxis:=actualOwnerEq106PositivePairAxes432 i j hij
    by_contra! hstrong
    have hq:v.t<chord ((Xh idH).fineGroup f):=by
      change v.t<chord (plaquetteGroup (actualOldNativeAffineSignedField432 Uheld idH)
        f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))
      rw [actualOldNativeAffineSignedFieldIdentity432]
      change v.t<chord (plaquetteGroup Uheld u (orderedFaceAxis (actualOwnerEq106PositivePair432 i j hij) 0)
        (orderedFaceAxis (actualOwnerEq106PositivePair432 i j hij) 1))
      rw [haxis.1,haxis.2]
      exact hstrong
    have hd:dist x (fine idH f)≤2*r:=by
      change dist x (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 idH u))≤2*r
      rw [actualOldNativeAffineSiteIdentity432]
      exact hFineParent e he u hu
    have hinner:=actualOldNativeH200StrongFineWide432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc hSites o hr hδ ht hδsmall hχ hB idH f x hx hq hd
    rw [hOuter] at hinner
    contradiction
  · intro e he q
    by_contra! hstrong
    have hq:2*Wth*v.t<chord ((Xh idH).noiseGroup q):=by
      change 2*Wth*v.t<chord (actualOldNativeAffineSignedField432 V idH q*
        (actualOldNativeAffineSignedField432 Qheld idH q)⁻¹)
      rw [actualOldNativeAffineSignedFieldIdentity432,actualOldNativeAffineSignedFieldIdentity432]
      exact hstrong
    have hd:dist x (noise idH q)≤2*r:=by
      change dist x (toNativeSite (actualOldNativeAffineSignedSite432 idH
        (physicalParent (m:=M.val) step.L e.1)))≤2*r
      rw [actualOldNativeAffineSiteIdentity432,hpa]
      exact (hE e he).trans hBsmall
    have hinner:=actualOldNativeH200StrongNoiseWide432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc hSites o hr ht hW hχ hB idH q x hx hq hd
    rw [hOuter] at hinner
    contradiction
  · intro e he c
    have hd:dist (actualOldNativePhysicalColumnAnchor432 N M step.L (e,c)) x≤104*r:=by
      change dist (nativeCenteredParent (m:=M.val) step.L e.1) x≤104*r
      rw [dist_comm]
      exact (hE e he).trans (hBsmall.trans (by linarith only [hr]))
    exact actualOldNativeOwnerLocalHeldCoordinate432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc hSites o hr ht hcchart hχ hB x hx (e,c) hd
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerLocalEq106Reads432
