import ActualOldNativeCanonicalHeldInstalledOwnerComplex432
import ActualOldNativeSignedOwnerAnchorIncidence432
import ActualOldNativeInstalledOwnerProfile432
import ActualOldNativeInnerChosenFinePrice432
import ActualOldNativeInnerChosenNoisePrice432
import ActualInnerChosenSeedCount432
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


/-! An actual selected fine seed in the one inner component is counted
once in every signed channel; the same mandatory profile gives its
literal threshold, not a guessed strong seed or independent owner. -/

/-! Original typed chosen roster in one true inner owner. Map the
physical selected fine and noise seed labels back into the exact signed
channel; each selected typed seed counts once, not its incident sites
or the 384 channels. -/
local instance rootChosenFaceDecEq20270102 : DecidableEq (RegisteredFace N.val):=Classical.decEq _
local instance rootChosenBondDecEq20270102 : DecidableEq (RegisteredBond M.val):=Classical.decEq _
local instance rootChosenTypeDecEq20270102 : DecidableEq (RegisteredFace N.val⊕(RegisteredBond M.val⊕Flag)):=inferInstance
theorem actualOldNativeInnerChosenCountSigned432 (βc:ℂ)
    (hSites:sites0=generatedSeedSites Xbar step.L flag Sf Sn Bad)
    (o:originalFullSeedComponent851 sites0 r)(A:ActualInnerComponent sites0 r)
    (hA:A∈actualInnerOwnersOfFull sites0 r o)(hr:0≤r)
    (hδ:0<δ)(hW:0<Wth)(ht:0<v.t)(hχ:∀z,0≤z→z≤1→χ z=1)
    (hB:actualOldNativeCanonicalHeldInstalledOwnerComplex432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc o≠0)
    (h:H):
    (actualInnerSeeds sites0 r A).card≤
      actualN (Xh h) (rawOwned (actualInnerMask sites0 r A) (fine h))
        (rawOwned (actualInnerMask sites0 r A) (noise h))
        (actualInnerChosenImage432 Sf Sn Bad sites0 r A).toRight.toRight δ Wth:=by
  let E:=actualInnerChosenImage432 Sf Sn Bad sites0 r A
  let ef:=actualOldNativeAffineRegisteredFaceEquiv432 (n:=N.val) h
  let eb:=actualOldNativeAffineSignedStoredEquiv432 (n:=M.val) h
  let Ef:=E.toLeft.map ef.symm.toEmbedding
  let Eb:=E.toRight.toLeft.map eb.symm.toEmbedding
  let G0:=E.toRight.toRight
  let Af:=rawOwned (actualInnerMask sites0 r A) (fine h)
  let Ab:=rawOwned (actualInnerMask sites0 r A) (noise h)
  have hF:∀ q∈Ef,actualInnerMask sites0 r A (fine h q)=true ∧ δ*v.t≤chord ((Xh h).fineGroup q):=by
    intro q hq
    obtain ⟨p,hp,hpq⟩:=Finset.mem_map.mp hq
    change ef.symm p=q at hpq
    have he:ef q=p:=by rw [←hpq,Equiv.apply_symm_apply]
    have hpE:(Sum.inl p : RegisteredFace N.val⊕(RegisteredBond M.val⊕Flag))∈E:=Finset.mem_toLeft.mp hp
    obtain ⟨s0,hs,hv⟩:=Finset.mem_image.mp hpE
    have hval:s0.val = .inl (ef q):=by rw [he];exact hv
    exact actualOldNativeInnerChosenFinePrice432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc hSites o A hA hr hδ ht hχ hB h q s0 hs hval
  have hN:∀ b∈Eb,actualInnerMask sites0 r A (noise h b)=true ∧ Wth*v.t≤chord ((Xh h).noiseGroup b):=by
    intro b0 hb0
    obtain ⟨p,hp,hpq⟩:=Finset.mem_map.mp hb0
    change eb.symm p=b0 at hpq
    have he:eb b0=p:=by rw [←hpq,Equiv.apply_symm_apply]
    have hpE:(Sum.inr (Sum.inl p) : RegisteredFace N.val⊕(RegisteredBond M.val⊕Flag))∈E:=
      Finset.mem_toRight.mp (Finset.mem_toLeft.mp hp)
    obtain ⟨s0,hs,hv⟩:=Finset.mem_image.mp hpE
    have hval:s0.val = .inr (.inl (eb b0)):=by rw [he];exact hv
    exact actualOldNativeInnerChosenNoisePrice432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc hSites o A hA hr hW ht hχ hB h b0 s0 hs hval
  have hAf:Ef⊆Af:=by
    intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hF q hq).1⟩
  have hAb:Eb⊆Ab:=by
    intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hN q hq).1⟩
  have hc:=actualListedCountNativeSuperset (Xh h) Ef Af Eb Ab G0 δ Wth hAf hAb
    (fun q hq=>(hF q hq).2) (fun q hq=>(hN q hq).2)
  have hcard:(actualChosenSeeds Ef Eb G0).card=(actualInnerSeeds sites0 r A).card:=by
    rw [actualChosenSeedCard]
    dsimp only [Ef,Eb,G0]
    rw [Finset.card_map,Finset.card_map]
    rw [←actualChosenSeedCard E.toLeft E.toRight.toLeft E.toRight.toRight]
    exact actualInnerChosenTypedCard432 Sf Sn Bad sites0 r A
  rw [hcard] at hc
  exact hc
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInnerChosenCountSigned432
