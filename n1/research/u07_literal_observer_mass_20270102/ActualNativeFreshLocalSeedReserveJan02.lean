import ActualOldNativeInnerChosenCountSigned432
import ActualOldNativeOwnerSignedFineClosures432
import ActualOldNativeOwnerSignedFlagCover432
import ActualOldNativeUnaffectedAnchor432
import OriginalActualLocalOwnerClosureRawSeed851

/-! Direct local actual original chosen seed source. Literal
chosen subtype, actual same canonical held factor nonzero.
Source-only until the original large dependency coimport.
No new physical energy assumption or aggregate count. -/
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
open XuGap.ActualOwnerEnergyBinding851 XuGap.ActualNativeOwnerSeedCount851 XuGap.ActualLocalOwnerRawSeed851
open XuGap.ActualLocalOwnerClosureRawSeed851 XuGap.ActualCompleteFineReserve851
  XuGap.ActualNativeReserveFromCarry851 XuGap.ActualNativeOwnerFineCount851
  XuGap.ActualOwnerFineFromCarry851 XuGap.ActualOwnerRawFromNative851
  XuGap.ActualNativeOwnerRawReserve851 XuGap.ActualNativeOwnerSupport851
  XuGap.ActualVeryLargeSeedPrice851 XuGap.ActualAffectedSeedLossAbsorption851
  XuGap.ActualOwnerSeedAbsorption851 XuGap.ActualOwnerLossPartition851
  XuGap.ActualFlagWitnessShare851 XuGap.ActualFailedSelectorWitnessPrice851
  XuGap.ActualAffectedCoarseBoxPrice851 XuGap.ActualFlagCoverFromBox851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootSeedGeoNUnique20270102ChosenCountV5 : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedGeoMUnique20270102ChosenCountV5 : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedGeoMetricUnique20270102ChosenCountV5 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance rootSeedGeoNonemptyUnique20270102ChosenCountV5 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local notation "Flag"=>NativeSite M.val
local notation "flag"=>(id:Flag→NativeSite M.val)
variable (Bad:Finset Flag)
local notation "Seed"=>actualChosenSeeds Sf Sn Bad
variable (sites0:↥(actualChosenSeeds Sf Sn Bad)→Finset (NativeSite M.val))
variable (tag:PS M.val→FrameOrder)(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A0"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites0 r tree
local instance rootSeedGeoActUnique20270102ChosenCountV5 : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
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




/-- The original generated seed geometry uses only the registered
face site/axes and bond key. All those fields are definitionally
the same for every registeredOrdinaryInput at the same mesh. -/
theorem actualNativeFreshRegisteredSeedGeometryJan02
    (S' : ActualDiagonalPoleSplit)(step':ActualOrdinaryHistoryStep)
    (row':ActualOrdinaryRowConstants)(v':ActualPhysicalRowScalars)
    (U Ubar':Config N.val)(V' Q':Config M.val)(cut':ℕ):
    generatedSeedSites (registeredOrdinaryInput S' step' row' v' U Ubar' V' Q' cut')
      step.L flag Sf Sn Bad = generatedSeedSites Xbar step.L flag Sf Sn Bad:=by
  funext p
  cases hp:p.val with
  | inl f => simp [generatedSeedSites,hp,physicalFineIncident,registeredOrdinaryInput]
  | inr q => cases q <;> simp [generatedSeedSites,hp,physicalNoiseIncident,registeredOrdinaryInput]

local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "Cc"=>RegisteredFace M.val
local notation "K"=>RegisteredComplement M.val
variable (A:ActualInnerComponent sites0 r)(h:H)
local notation "X0"=>Xh h
local notation "Af"=>rawOwned (actualInnerMask sites0 r A) (fine h)
local notation "Ab"=>rawOwned (actualInnerMask sites0 r A) (noise h)
local notation "Ac"=>rawOwned (actualInnerMask sites0 r A) (coarse h)
local notation "Ak"=>rawOwned (actualInnerMask sites0 r A) (compl h)
local notation "G0"=>(actualInnerChosenImage432 Sf Sn Bad sites0 r A).toRight.toRight
variable (R:ℕ)(k ρ Tlarge δc:ℝ)
local notation "Aff"=>(show Finset Cc from by classical exact (Ac.filter (fun q:Cc=>¬actualOldNativeUnaffectedAnchor432 S step row v Uheld Ubar V Qheld cut
  (actualOldNativeAffineSignedSite432 h q.1) ρ Tlarge)))
local notation "Box0" => actualOldNativeSignedFineBox432 (N:=N) step.L R h
local notation "Bd" => actualOldNativeSignedNoiseBox432 h
local notation "Med" => fun q:Cc=>actualOldNativeCoarseFaceIncident432 (actualOldNativeAffineRegisteredFaceEquiv432 h q)
local notation "FW" => actualFineFlagWitnesses G0 Ac Med Box0
local notation "BW" => actualNoiseFlagWitnesses G0 Ac Med Bd
local notation "Kinc" => (max 4 (max (4*(6*(2*R+1)^4)) (4*486)):ℕ)

theorem actualNativeFreshLocalSeedReserveJan02 (βc:ℂ)
    (hBadEq:Bad=actualOldNativeOutputBadSites432 S step row v Ubar Ubar V Qbar cut)
    (hSites:sites0=generatedSeedSites Xbar step.L flag Sf Sn Bad)
    (o:originalFullSeedComponent851 sites0 r)(hA:A∈actualInnerOwnersOfFull sites0 r o)(hr:1≤r)
    (hδ:0<δ)(hδsmall:2*δ≤1)(hW:0<Wth)
    (hχone:∀z,0≤z→z≤1→χ z=1)(hχzero:∀z,4≤z→χ z=0)
    (hB:actualOldNativeCanonicalHeldInstalledOwnerComplex432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc o≠0)
    (hSelCut:v.rsel*Real.log (2/v.t)≤(step.L:ℝ)*(r-1))
    (hRad:(cut:ℝ)/(step.L:ℝ)+1≤18*r)
    (hm:1<M.val)(hk:0≤k)(hRadB:(R:ℝ)+4≤18*r)
    (hRadN:(4:ℝ)≤18*r)
    (hStageSmall:Tlarge*(k*(6*(step.L:ℝ)^4*(2*(R:ℝ)+1)^4)+4)≤δc)
    (hBox:∀q∈Ac,chord ((X0).coarseGroup q)≤fineBoxValue (X0) Box0 k (q,0)+noiseBoxValue (X0) Bd (q,0))
    (Lcap Bfine Bnoise Cpath Cf Cnoise Ca Vcap E Bdef c:ℝ)
    (hcd:0≤(X0).cd)(hκ:0≤(X0).κ)(hcdc:0≤(X0).cdc)(hbf:0≤(X0).bf)(ht:0<(X0).t)(hs:0<(X0).rsel)(hTc:0≤(X0).tc)(hfit:(X0).tc≤2*(X0).t)
    (hL:0≤Lcap)(hBf:0≤Bfine)(hBn:0≤Bnoise)(hC:0≤Cpath)(hδc:δc≤1)(hbc:(X0).bc≤(X0).cdc/8)
    (hc:0≤c)
    (hell:∀ p:Cc,∀ a:Fin 3,∑ q:Cc×Fin 3,|(X0).ellc (p,a) q| * Real.exp ((X0).dc p q.1/(X0).rsel)≤Lcap)
    (hMf:∀ p:F,∀ i:Fin 2,∀ a:Fin 3,∑ q:CC Cc,|(X0).M (.inl (p,i,a)) q|≤Bfine)
    (hMn:∀ b:B,∀ a:Fin 3,∑ q:CC Cc,|(X0).M (.inr (b,a)) q|≤Bnoise)
    (hpreQuad:24*Bfine*carryCap (X0) Lcap≤Real.sqrt (X0).cd*δ)
    (hpreLinear:12*Bfine*carryCap (X0) Lcap*Real.sqrt (X0).cd≤(X0).bf)
    (hpreOmit:24*Bfine*carryCap (X0) Lcap*Cpath*(nativeCountCap (X0)+1)≤(X0).bf)
    (hpreNoise:24*Bnoise*carryCap (X0) Lcap≤Real.sqrt (X0).κ*Wth)
    (hrow:∀ p:F,∀ a:Fin 3,∑ q:F×Fin 3,|(X0).ell (p,a) q|≤Cpath)
    (hcol:∀ q:F×Fin 3,∑ p:F×Fin 3,|(X0).ell p q|≤Cpath)
    (hface:Function.Injective (fun p:F=>((X0).fx p,(X0).fμ p,(X0).fν p)))
    (hd:∀ p q:F,(X0).df p q=faceDist (fineAnchor (X0)) p q)
    (hT:0<Tlarge)(htT:(X0).t≤Tlarge)(hWT:2*Wth*(X0).t≤Tlarge)
    (hCountW:c*(Kinc+1:ℝ)≤(X0).cd*δ^2/4)(hCountF:c*(Kinc+1:ℝ)≤(X0).bf/4)(hCountB:c*(Kinc+1:ℝ)≤(X0).κ*Wth^2/4)
    (hCountC:c*(Kinc+1:ℝ)*(X0).t^2≤(X0).cdc/4*(X0).tc^2)
    (hV:0≤Vcap)(hCarry:∀ q:CC Cc,|carry (X0).eval q|≤Vcap)
    (hSmall:∀ q∈Ac\Aff,∀ i:Fin 2,∀ a:Fin 3,
      |((X0).eval.Mᵀ *ᵥ eAll (X0).eval) (q,i,a)-(X0).eval.coarse (q,i,a)|≤E)
    (hDef:∀ q∈Ac\Aff,∀ i:Fin 2,∀ a:Fin 3,∑ p:CC Cc,|defectMatrix (X0).eval (q,i,a) p|≤Bdef)
    (hNoLarge:∀ q∈Ac\Aff,chord ((X0).coarseGroup q)≤δc)
    (hCf:0≤Cf)(hCn:0≤Cnoise)(hCa:0≤Ca)(hFine:Cf≤(X0).bf/16)(hNoise:Cnoise/(2*Wth)≤(X0).κ/16)
    (hLargeFine:Ca*(X0).t≤((X0).bf/16)*Tlarge)(hLargeNoise:Ca*(X0).t^2≤((X0).κ/16)*Tlarge^2)
    (hNumericalAffected:(∑ q∈Aff,(coarseLoss (X0) δc q+|mismatchEnergy (X0).eval q|+|defectEnergy (X0).eval q|))≤
      Cf*fineLinear (X0) Af+Cnoise*(X0).t*(∑ b∈veryNoise (X0) Ab (2*Wth*(X0).t),chord ((X0).noiseGroup b))+
      Ca*(X0).t^2*((veryFine (X0) Af Tlarge).card:ℝ)+Ca*(X0).t^2*((veryNoise (X0) Ab Tlarge).card:ℝ))
    (hDelayedUnaffected:((X0).cdc*(X0).tc^4/8+6*Vcap*E+3*Vcap^2*Bdef)*((Ac\Aff).card:ℝ)≤
      c/4*(X0).t^2*(actualN (X0) Af Ab G0 δ Wth:ℝ)):
    c/4*v.t^2*((actualInnerSeeds sites0 r A).card:ℝ)≤rawOwner (X0) Af Ab Ac Ak:=by
  classical
  have hr0:0≤r:=by linarith
  have hClos:=actualOldNativeOwnerSignedFineClosures432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a β hδQ steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
    selectedK Xsupport βc hSites o A hA hr0 hδ ht hδsmall hχzero hB hs hSelCut hRad h
  have hFlags:=actualOldNativeOwnerSignedFlagCover432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a β hδQ steps row v cut Sf Sn Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
    selectedK Xsupport βc hBadEq hSites o A hA hr hδ ht hδsmall hW hχzero hB
    R k Tlarge δc h hm hk hT htT hWT hRadB hRadN hStageSmall hBox
  have hCnt:=actualOldNativeInnerChosenCountSigned432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a β hδQ steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
    selectedK Xsupport βc hSites o A hA hr0 hδ hW ht hχone hB h
  have hAff:Aff⊆Ac:=Finset.filter_subset _ _
  have hMedium:∀q∈mediumSet (X0) Ac δc,(Med q).card≤Kinc:=
    fun q hq=>hFlags.2.1 q (Finset.mem_filter.mp hq).1
  have hFineFlag:∀p∈veryFine (X0) Af Tlarge,(FW p).card≤Kinc:=
    fun p hp=>hFlags.2.2.1 p (Finset.mem_filter.mp hp).1
  have hNoiseFlag:∀b∈veryNoise (X0) Ab Tlarge,(BW b).card≤Kinc:=
    fun b hb=>hFlags.2.2.2 b (Finset.mem_filter.mp hb).1
  have hWT':Wth*(X0).t≤Tlarge:=by
    have h0:0≤Wth*(X0).t:=mul_nonneg hW.le ht.le
    linarith
  have hRaw:=actualLocalOwnerRawSeed (X0) Af Ab Ac Aff Ak G0
    δ Wth δc Lcap Bfine Bnoise Cpath Tlarge Cf Cnoise Ca Vcap E Bdef c Kinc
    Med FW BW hcd hκ hcdc hbf ht hs hTc hfit hL hBf hBn hC hδc hbc
    hδ.le hW hc hell hMf hMn hpreQuad hpreLinear hpreOmit hpreNoise hrow hcol hface hd
    hClos.1 hClos.2 hT htT hWT' hFlags.1 hMedium hFineFlag hNoiseFlag
    hCountW hCountF hCountB hCountC hAff hV hCarry hSmall hDef hNoLarge
    hCf hCn hCa hFine hNoise hLargeFine hLargeNoise hNumericalAffected hDelayedUnaffected
  have hn:((actualInnerSeeds sites0 r A).card:ℝ)≤(actualN (X0) Af Ab G0 δ Wth:ℝ):=by
    exact_mod_cast hCnt
  exact (mul_le_mul_of_nonneg_left hn (mul_nonneg (div_nonneg hc (by norm_num)) (sq_nonneg v.t))).trans hRaw

end
end Step17Source.Occupied.Marked
