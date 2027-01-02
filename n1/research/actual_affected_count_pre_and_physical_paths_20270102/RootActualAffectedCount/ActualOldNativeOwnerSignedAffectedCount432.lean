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
local instance rootSeedGeoNUnique20270102AffectedCount : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedGeoMUnique20270102AffectedCount : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedGeoMetricUnique20270102AffectedCount : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance rootSeedGeoNonemptyUnique20270102AffectedCount : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local instance rootSeedGeoActUnique20270102AffectedCount : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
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


theorem actualOldNativeOwnerSignedAffectedCount432 (βc:ℂ)
    (hSites:sites0=generatedSeedSites Xbar step.L flag Sf Sn Bad)
    (o:originalFullSeedComponent851 sites0 r)(A:ActualInnerComponent sites0 r)
    (hA:A∈actualInnerOwnersOfFull sites0 r o)(hr:1≤r)
    (hδ:0<δ)(ht:0<v.t)(hδsmall:2*δ≤1)(hW:0<Wth)(hχ:∀u,4≤u→χ u=0)
    (hB:actualOldNativeCanonicalHeldInstalledOwnerComplex432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc o≠0)
    (h:H)(ρ Tbig:ℝ)(hρ0:0≤ρ)(hρ:ρ≤r)(htT:v.t≤Tbig)(hWT:2*Wth*v.t≤Tbig):
    let Af:=rawOwned (actualInnerMask sites0 r A) (fine h)
    let Ab:=rawOwned (actualInnerMask sites0 r A) (noise h)
    let Ac:=rawOwned (actualInnerMask sites0 r A) (coarse h)
    let Aff:Finset (RegisteredFace M.val):=by
      classical
      exact Ac.filter (fun q:RegisteredFace M.val=>¬actualOldNativeUnaffectedAnchor432 S step row v Uheld Ubar V Qheld cut
        (actualOldNativeAffineSignedSite432 h q.1) ρ Tbig)
    (Aff.card:ℝ)≤256*(1+(ρ+4))^4*(((veryFine (Xh h) Af Tbig).card:ℝ)+
      ((veryNoise (Xh h) Ab Tbig).card:ℝ)):=by
  classical
  intro Af Ab Ac Aff
  have hWitness:∀q∈Aff,(∃p∈veryFine (Xh h) Af Tbig,dist (coarse h q) (fine h p)≤ρ+4)∨
    (∃b∈veryNoise (Xh h) Ab Tbig,dist (coarse h q) (noise h b)≤ρ+4):=by
    intro q hq
    have hq0:q∈Ac:=(Finset.mem_filter.mp hq).1
    have hx:actualInnerMask sites0 r A (coarse h q)=true:=(Finset.mem_filter.mp hq0).2
    have hw:= (Finset.mem_filter.mp hq).2
    rw [actualOldNativeUnaffectedAnchor432,not_and_or,not_not,not_not] at hw
    rcases hw with ⟨p0,hp0,u,hu,hd⟩|⟨b0,hb0,u,hu,hd⟩
    · let ef:=actualOldNativeAffineRegisteredFaceEquiv432 (n:=N.val) h
      let p:=ef.symm p0
      have he:ef p=p0:=ef.apply_symm_apply p0
      have hh:=actualOldNativeAffineRegisteredFaceChord432 h Uheld p
      change chord ((Xh h).fineGroup p)=chord ((X).fineGroup (ef p)) at hh
      rw [he] at hh
      have hch:Tbig<chord ((Xh h).fineGroup p):=hh.symm ▸ hp0
      let v0:=nativeCenteredParent (m:=M.val) step.L p0.1
      have hu0:dist v0 u≤2:=actualOldNativeMandatoryFineRootDist432 X step.L hNM p0 u hu
      have hf0:=actualOldNativeSignedFineCornerDist432 step.L hNM h p
      change dist (nativeCenteredParent (m:=M.val) step.L (ef p).1) (fine h p)≤2 at hf0
      rw [he] at hf0
      have hnear:dist (coarse h q) (fine h p)≤ρ+4:=by
        change dist (coarse h q) u≤ρ at hd
        linarith [dist_triangle (coarse h q) u (fine h p),dist_triangle u v0 (fine h p),dist_comm u v0]
      have hpA:=actualOldNativeStrongFineAtInner432 (hNM:=hNM) T V axialDecode member decode
        δF δQ Cn a β hδQ steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
        selectedK Xsupport βc hSites o A hA (le_trans (by norm_num) hr) hδ ht hδsmall hχ hB h (coarse h q) p hx
        (htT.trans_lt hch) (by rw [dist_comm];exact hnear.trans (by linarith))
      exact Or.inl ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpA⟩,hch⟩,hnear⟩
    · let eb:=actualOldNativeAffineSignedStoredEquiv432 (n:=M.val) h
      let b:=eb.symm b0
      have he:eb b=b0:=eb.apply_symm_apply b0
      have hh:=actualOldNativeSignedNoiseRelativeChord432 V Qheld h b
      change chord ((Xh h).noiseGroup b)=chord ((X).noiseGroup (eb b)) at hh
      rw [he] at hh
      have hch:Tbig<chord ((Xh h).noiseGroup b):=hh.symm ▸ hb0
      let v0:=toNativeSite b0.1
      have hu0:dist v0 u≤1:=actualOldNativeMandatoryNoiseRootDist432 X b0 u hu
      have hb0':=actualOldNativeSignedNoiseEndpointDist432 h b
      change dist (toNativeSite (eb b).1) (noise h b)≤1 at hb0'
      rw [he] at hb0'
      have hnear:dist (coarse h q) (noise h b)≤ρ+4:=by
        change dist (coarse h q) u≤ρ at hd
        linarith [dist_triangle (coarse h q) u (noise h b),dist_triangle u v0 (noise h b),dist_comm u v0]
      have hbA:=actualOldNativeStrongNoiseAtInner432 (hNM:=hNM) T V axialDecode member decode
        δF δQ Cn a β hδQ steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
        selectedK Xsupport βc hSites o A hA (le_trans (by norm_num) hr) ht hW hχ hB h b (coarse h q) hx
        (hWT.trans_lt hch) (by rw [dist_comm];exact hnear.trans (by linarith))
      exact Or.inr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbA⟩,hch⟩,hnear⟩
  let FF:=veryFine (Xh h) Af Tbig
  let BB:=veryNoise (Xh h) Ab Tbig
  let Roster:=FF.disjSum BB
  let site:RegisteredFace N.val⊕RegisteredBond M.val → NativeSite M.val:=Sum.elim (fine h) (noise h)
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
  have hc:=XuGap.ActualOwnerAnchorCount851.actualAnchorOwnedCount Roster site Aff
    (coarse h) orient hinj (ρ+4) (by linarith) (by
      intro q hq
      obtain hf|hb:=hWitness q hq
      · obtain ⟨p,hp,hd⟩:=hf
        refine ⟨.inl p,by simp [Roster,FF,hp],?_⟩
        change dist (fine h p) (coarse h q)≤ρ+4
        rwa [dist_comm]
      · obtain ⟨b,hb,hd⟩:=hb
        refine ⟨.inr b,by simp [Roster,BB,hb],?_⟩
        change dist (noise h b) (coarse h q)≤ρ+4
        rwa [dist_comm])
  simpa [Roster,FF,BB,Finset.card_disjSum,Nat.cast_add] using hc
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerSignedAffectedCount432
