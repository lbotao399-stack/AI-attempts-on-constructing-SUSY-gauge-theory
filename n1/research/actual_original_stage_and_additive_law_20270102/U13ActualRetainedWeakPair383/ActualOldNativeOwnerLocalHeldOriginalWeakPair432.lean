import ActualOldNativeOwnerLocalHeldRelativeReads432
import ActualOldOrdinaryOriginalTupleWeakPairFixed432
/-! Exact owner-local physical hRel from the original Eq(10.6) source, feeding the same literal old direct weak pair with constants fixed before periods. -/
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
open XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualReplicaParent851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootSeedGeoNUnique20270102U13OwnerOriginalWeakPair : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedGeoMUnique20270102U13OwnerOriginalWeakPair : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedGeoMetricUnique20270102U13OwnerOriginalWeakPair : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance rootSeedGeoNonemptyUnique20270102U13OwnerOriginalWeakPair : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local instance rootSeedGeoActUnique20270102U13OwnerOriginalWeakPair : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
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

theorem actualOldNativeOwnerLocalHeldOriginalWeakPair432 (βc:ℂ)
    (hSites:sites0=generatedSeedSites Xbar step.L flag Sf Sn Bad)
    (o:originalFullSeedComponent851 sites0 r)(hr:0≤r)
    (hδ:0<δ)(ht:0<v.t)(hδsmall:2*δ≤1)(hW:0<Wth)(hcchart:0<cchart)
    (hχ:∀s:ℝ,4≤s→χ s=0)
    (hOwner:actualOldNativeCanonicalHeldInstalledOwnerComplex432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc o≠0)
    (x:NativeSite M.val)(hx:nativeFullH200Mask sites0 r o x=true)
    (hOuter:actualInnerUnionMask sites0 r o x=false)
    (E:Finset (Link N.val))(B:ℝ)(K:ℕ)
    (hE:∀e∈E,dist x (nativeCenteredParent (m:=M.val) step.L e.1)≤B)
    (hBudget:B+(((2*step.L+2*K+2+2)/step.L+1:ℕ):ℝ)≤2*r)
    (hK:4*step.L≤K)(hL:2≤step.L)(hM:1<M.val)
    (hPeriod:2*(2*step.L+2*K+2)+2<N.val)
    (hsmall:3*(K:ℝ)*(6*v.t*(2*((2*step.L+2*K+2:ℕ):ℝ)+2))<1)
    (hpass:3*(K:ℝ)*(6*v.t*(2*((2*step.L+2*K+2:ℕ):ℝ)+2))<δF)
    (hLift:∀i:I,(canonicalRoute ((T idH).lift i)).length≤K)
    (hPLen:∀i j oo,(actualOrderedLiftRoute oo ((T idH).lift j-(T idH).lift i)).length≤K)
    (hRLen:∀i oo,(actualOrderedLiftRoute oo ((T idH).lift i)).length≤K)
    (tail:List ActualOrdinaryHistoryStep)(hAd:ActualOldOrdinarySpinAdmitted432 (step::tail))
    (hm:1≤step.J-1)(hodd:∀q∈step::tail,q.L%2=1)
    (cutAP:Fin 4→ZMod N.val)(xbase:LiftVector)(j₁ j₂:Fin 4)(p₁ p₂ b₁ b₂ m₁ m₂:Bool)
    (μ₁ μ₂:Fin 4)(weight:ℝ)(u:LiftVector)(c₁ e₁ c₂ e₂:Fin 3)
    (hweight:0≤weight)(hWeightRate:weight*(step.L:ℝ)≤actualOldOrdinaryOriginalTupleWeakPairRate432 step.J/4):
    let η:=actualOldOrdinaryOriginalTupleWeakPairRate432 step.J
    let Λ:=actualOldOrdinaryOriginalTupleWeakPairConstant432 step.J
    let Δ:=actualOldNativeRelativeCopyConstant432 step.L K (2*Wth)*v.t
    let Ulen:ℝ:=(actualOrdinaryEllCoverLength432 u:ℝ)/(step.L:ℝ)
    let R:ℝ:=(step.L:ℝ)*(Ulen+8)
    let M₁:=if m₁ then 2*Δ*R else 1
    let M₂:=if m₂ then 2*Δ*R else 1
    let C:=16*Λ b₁*Λ b₂*(step.L:ℝ)/(step.L:ℝ)^
      (actualOldOrdinaryEndOrder432 b₁+actualOldOrdinaryEndOrder432 b₂)
    let W:=fun d=>actualOldOrdinaryOriginalWeakPairWeighted432 N.val M.val step tail
      (actualOldOrdinaryOriginalTupleField432 Uheld) (actualOldOrdinaryOriginalTupleField432 Ubar)
      cutAP (actualOldOrdinaryOriginalFunctionReadSet432 E) xbase
      j₁ j₂ p₁ p₂ b₁ b₂ m₁ m₂ μ₁ μ₂ weight u d c₁ e₁ c₂ e₂
    Summable W ∧ (∑'d:LiftVector,W d)≤M₁*M₂*
      (Real.exp ((η/4)*(Ulen+8))*(25*C*(1+Ulen)^2*Real.exp (4*(η/2)+(η/2)*Ulen)*
        ∑'z:LiftVector,(1+(actualOrdinaryEllCoverLength432 z:ℝ))^2*
          Real.exp (-(η-η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)))):=by
  classical
  let Δ:=actualOldNativeRelativeCopyConstant432 step.L K (2*Wth)*v.t
  have hRel:=actualOldNativeOwnerLocalHeldRelativeReads432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a β hδQ steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
    selectedK Xsupport βc hSites o hr hδ ht hδsmall hW hcchart hχ hOwner x hx hOuter E B K hE hBudget
    hK hL hM hPeriod hsmall hpass hLift hPLen hRLen
  have hΔ:0≤Δ:=by unfold Δ actualOldNativeRelativeCopyConstant432;positivity
  have hRel':∀e∈E,actualOldNativeRelativeChord432 (Uheld e) (Ubar e)≤Δ:=hRel
  have hS:=actualOldOrdinaryOriginalTupleWeakPairFixed432 step.J
  exact hS.2.2 step tail rfl hAd hm hodd N.val M.val hNM Uheld Ubar cutAP E Δ hΔ hRel'
    xbase j₁ j₂ p₁ p₂ b₁ b₂ m₁ m₂ μ₁ μ₂ weight u c₁ e₁ c₂ e₂ hweight hWeightRate
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerLocalHeldOriginalWeakPair432
