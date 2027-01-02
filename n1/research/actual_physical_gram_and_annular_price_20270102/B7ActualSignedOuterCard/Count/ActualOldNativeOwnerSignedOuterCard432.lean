import ActualOldNativeOwnerSignedInnerCoarseCount432
import ActualOldNativeCoarseBoxRoster432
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
open XuGap.ActualSeedOwnerCardinality851 XuGap.ActualSelectedEnergyRoster851
open XuGap.ActualOwnerEnergyExponential851 XuGap.ActualCompulsoryOwnerFinal851
open XuGap.ActualInnerUnionReserve851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootSeedGeoNUnique20270102OuterCard : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedGeoMUnique20270102OuterCard : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedGeoMetricUnique20270102OuterCard : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance rootSeedGeoNonemptyUnique20270102OuterCard : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
variable (r:ℝ)

/-- Every outer H200 point lies within 200r+2 of an anchor of a literal
chosen seed in the same actual native 500r owner component. -/
theorem actualOldNativeOwnerH200AnchorCover432
    (hSites:sites0=generatedSeedSites Xbar step.L flag Sf Sn Bad)
    (o:originalFullSeedComponent851 sites0 r)(x:NativeSite M.val)
    (hx:nativeFullH200Mask sites0 r o x=true):
    ∃s∈nativeOwnerSeeds sites0 r o,dist (generatedSeedAnchor Xbar step.L flag Sf Sn Bad s) x≤200*r+2:=by
  classical
  simp only [nativeFullH200Mask,ownerH200,decide_eq_true_eq] at hx
  obtain ⟨s,hs,u,hu,hd⟩:=hx
  let g:=generatedSeedAnchor Xbar step.L flag Sf Sn Bad
  have hNear:dist (g s) u≤2:=by
    have hu':u∈generatedSeedSites Xbar step.L flag Sf Sn Bad s:=by rw [←hSites];exact hu
    change dist (generatedSeedAnchor Xbar step.L flag Sf Sn Bad s) u≤2
    rcases hs0:s.val with p|l
    · simp only [generatedSeedAnchor,hs0,Sum.elim_inl]
      exact actualOldNativeMandatoryFineRootDist432 Xbar step.L hNM p u (by simpa [generatedSeedSites,hs0] using hu')
    · rcases l with b|q
      · simp only [generatedSeedAnchor,hs0,Sum.elim_inr,Sum.elim_inl]
        exact (actualOldNativeMandatoryNoiseRootDist432 Xbar b u (by simpa [generatedSeedSites,hs0] using hu')).trans (by norm_num)
      · have he:u=flag q:=by simpa [generatedSeedSites,hs0] using hu'
        simp [generatedSeedAnchor,hs0,he]
  refine ⟨s,(nativeOwnerMembership sites0 r o s).2 hs,?_⟩
  linarith [dist_triangle (g s) u x,dist_comm u x]

/-- These are literal signed *anchor* counts, not a claim that unsigned
lower-face transport equals signed anchor on reversed axes.  For the
fine box count we inject via the signed site bijection while keeping the
orientation label unchanged; this exactly preserves the anchor. -/
theorem actualOldNativeOwnerSignedOuterCard432
    (hSites:sites0=generatedSeedSites Xbar step.L flag Sf Sn Bad)
    (o:originalFullSeedComponent851 sites0 r)(hr:0≤r)(h:H):
    let own:=outerOwner (actualInnerUnionMask sites0 r o) (nativeFullH200Mask sites0 r o)
    let Af:=rawOwned own (actualOldNativeOwnerFineAnchor432 (N:=N) (M:=M) step.L h)
    let Ab:=rawOwned own (actualOldNativeOwnerNoiseAnchor432 (M:=M) h)
    let Ac:=rawOwned own (actualOldNativeOwnerCoarseAnchor432 (M:=M) h)
    let R:=⌊200*r+2⌋₊
    Af.card≤6*step.L^4*(2*R+1)^4*nativeOwnerCount sites0 r o ∧
    (Ab.card:ℝ)≤256*(1+(200*r+2))^4*(nativeOwnerCount sites0 r o:ℝ) ∧
    (Ac.card:ℝ)≤256*(1+(200*r+2))^4*(nativeOwnerCount sites0 r o:ℝ):=by
  classical
  intro own Af Ab Ac R
  let OwnerSeeds:=nativeOwnerSeeds sites0 r o
  let g:=generatedSeedAnchor Xbar step.L flag Sf Sn Bad
  let fine:=actualOldNativeOwnerFineAnchor432 (N:=N) (M:=M) step.L h
  let noise:=actualOldNativeOwnerNoiseAnchor432 (M:=M) h
  let coarse:=actualOldNativeOwnerCoarseAnchor432 (M:=M) h
  have hCov(x:NativeSite M.val)(hx:own x=true):∃s∈OwnerSeeds,dist (g s) x≤200*r+2:=by
    have hfull:nativeFullH200Mask sites0 r o x=true:=by
      cases hF:nativeFullH200Mask sites0 r o x <;> simp [own,outerOwner,hF] at hx ⊢
    exact actualOldNativeOwnerH200AnchorCover432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v cut Sf Sn flag Bad sites0 r hSites o x hfull
  let ef:RegisteredFace N.val↪RegisteredFace N.val:=⟨fun p=>(actualOldNativeAffineSignedSite432 h p.1,p.2),by
    intro p q he
    apply Prod.ext
    · have hs:=congrArg (actualOldNativeAffineSignedSiteInv432 h) (congrArg Prod.fst he)
      simpa only [actualOldNativeAffineSignedSiteInvLeft432] using hs
    · change (actualOldNativeAffineSignedSite432 h p.1,p.2) = (actualOldNativeAffineSignedSite432 h q.1,q.2) at he
      exact (Prod.mk.inj he).2⟩
  let orient0:HistTwo:=Classical.choice (Fintype.card_pos_iff.mp (by decide:0<Fintype.card HistTwo))
  let q:↥(actualChosenSeeds Sf Sn Bad)→RegisteredFace M.val:=fun s=>(fromNativeSite (g s),orient0)
  let Bf:=fun s=>actualOldNativeRegisteredFineBox432 (N:=N) step.L R (q s)
  have heq(s:↥(actualChosenSeeds Sf Sn Bad)):toNativeSite (q s).1=g s:=by
    funext j
    exact fromNativeSiteCoord _ j
  have hf:Af.map ef⊆OwnerSeeds.biUnion Bf:=by
    intro p hp
    obtain ⟨f,hf,rfl⟩:=Finset.mem_map.mp hp
    obtain ⟨s,hs,hd⟩:=hCov (fine f) (Finset.mem_filter.mp hf).2
    apply Finset.mem_biUnion.mpr
    refine ⟨s,hs,?_⟩
    unfold Bf actualOldNativeRegisteredFineBox432
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [heq]
    change nativeSupDist (fine f) (g s)≤R
    have hh:((nativeSupDist (fine f) (g s)):ℝ)≤200*r+2:=by
      change dist (fine f) (g s)≤200*r+2
      simpa [dist_comm] using hd
    exact Nat.le_floor hh
  have hfc:Af.card≤6*step.L^4*(2*R+1)^4*OwnerSeeds.card:=by
    have h1:Af.card≤(OwnerSeeds.biUnion Bf).card:=by rw [←Finset.card_map ef];exact Finset.card_le_card hf
    calc
      _≤∑s∈OwnerSeeds,(Bf s).card:=h1.trans Finset.card_biUnion_le
      _≤∑s∈OwnerSeeds,6*step.L^4*(2*R+1)^4:=Finset.sum_le_sum (fun s _=>actualOldNativeRegisteredFineBoxRowCard432 step.L R step.hL hNM (q s))
      _=_:=by simp [Nat.mul_comm]
  let ob:=fun b:RegisteredBond M.val=>(b.2,(0:Fin 4))
  let oc:=fun q:RegisteredFace M.val=>(orderedFaceAxis q.2 0,orderedFaceAxis q.2 1)
  have hib:Function.Injective (fun b:RegisteredBond M.val=>(noise b,ob b)):=by
    intro p q he
    have hs:actualOldNativeAffineSignedSite432 h p.1=actualOldNativeAffineSignedSite432 h q.1:=
      siteCoordInjective _ _ (fun j=>congr_fun (congrArg Prod.fst he) j)
    have hi:=congrArg (actualOldNativeAffineSignedSiteInv432 h) hs
    have hs':p.1=q.1:=by simpa only [actualOldNativeAffineSignedSiteInvLeft432] using hi
    exact Prod.ext hs' (congrArg (fun z=>z.2.1) he)
  have hic:Function.Injective (fun q:RegisteredFace M.val=>(coarse q,oc q)):=by
    intro p q he
    have hs:actualOldNativeAffineSignedSite432 h p.1=actualOldNativeAffineSignedSite432 h q.1:=
      siteCoordInjective _ _ (fun j=>congr_fun (congrArg Prod.fst he) j)
    have hi:=congrArg (actualOldNativeAffineSignedSiteInv432 h) hs
    have hs':p.1=q.1:=by simpa only [actualOldNativeAffineSignedSiteInvLeft432] using hi
    have ho:oc p=oc q:=congrArg Prod.snd he
    have hi:=congrArg Prod.fst ho
    have hj:=congrArg Prod.snd ho
    change orderedFaceAxis p.2 0=orderedFaceAxis q.2 0 at hi
    change orderedFaceAxis p.2 1=orderedFaceAxis q.2 1 at hj
    apply Prod.ext hs'
    apply Subtype.ext
    rw [actualOldNativeOrderedFaceAxes432 p.2,actualOldNativeOrderedFaceAxes432 q.2,hi,hj]
  have hb:=XuGap.ActualOwnerAnchorCount851.actualAnchorOwnedCount OwnerSeeds g Ab noise ob hib (200*r+2) (by linarith) (fun p hp=>hCov (noise p) (Finset.mem_filter.mp hp).2)
  have hc:=XuGap.ActualOwnerAnchorCount851.actualAnchorOwnedCount OwnerSeeds g Ac coarse oc hic (200*r+2) (by linarith) (fun p hp=>hCov (coarse p) (Finset.mem_filter.mp hp).2)
  exact ⟨hfc,hb,hc⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerH200AnchorCover432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerSignedOuterCard432
