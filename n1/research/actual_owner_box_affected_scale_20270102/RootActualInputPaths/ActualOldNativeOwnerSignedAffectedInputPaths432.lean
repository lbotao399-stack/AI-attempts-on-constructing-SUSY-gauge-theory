import ActualOldNativeCanonicalHeldInstalledOwnerComplex432
import ActualOldNativeSignedOwnerAnchorIncidence432
import ActualOldNativeInstalledOwnerProfile432
import ActualOldNativeStrongFineAtInner432
import ActualOldNativeStrongNoiseAtInner432
import ActualOldNativeCanonicalSignedMixedRowsSupport432
import OriginalActualAffectedNativeFineSource851
import OriginalActualAffectedNativeNoiseBound851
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
open XuGap.ActualAffectedNativeFineSource851 XuGap.ActualAffectedNativeFineBound851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootSeedGeoNUnique20270102FineClosure : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedGeoMUnique20270102FineClosure : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedGeoMetricUnique20270102FineClosure : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance rootSeedGeoNonemptyUnique20270102FineClosure : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local instance rootSeedGeoActUnique20270102FineClosure : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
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


theorem actualOldNativeOwnerSignedAffectedInputPaths432 (βc:ℂ)
    (hSites:sites0=generatedSeedSites Xbar step.L flag Sf Sn Bad)
    (o:originalFullSeedComponent851 sites0 r)(A:ActualInnerComponent sites0 r)
    (hA:A∈actualInnerOwnersOfFull sites0 r o)(hr:0≤r)
    (hδ:0<δ)(ht:0<v.t)(hδsmall:2*δ≤1)(hW:0<Wth)(hχ:∀u,4≤u→χ u=0)
    (hB:actualOldNativeCanonicalHeldInstalledOwnerComplex432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc o≠0)
    (hRad:2*((cut:ℝ)/(step.L:ℝ)+1)≤18*r)(h:H):
    let Af:=rawOwned (actualInnerMask sites0 r A) (fine h)
    let Ab:=rawOwned (actualInnerMask sites0 r A) (noise h)
    let Ac:=rawOwned (actualInnerMask sites0 r A) (coarse h)
    (∀q:CC (RegisteredFace M.val),q.1∈Ac→∀z0:RegisteredFace N.val×Fin 3,z0.1∉Af→
      (Xh h).t<chord ((Xh h).fineGroup z0.1)→∀p:FC (RegisteredFace N.val),
      (Xh h).M (.inl p) q=0 ∨ fineCoef (Xh h) z0 p=0) ∧
    (∀q:CC (RegisteredFace M.val),q.1∈Ac→∀b:BC (RegisteredBond M.val),b.1∉Ab→
      2*Wth*(Xh h).t<chord ((Xh h).noiseGroup b.1)→(Xh h).M (.inr b) q=0):=by
  classical
  intro Af Ab Ac
  have hc:0≤(cut:ℝ)/(step.L:ℝ):=div_nonneg (Nat.cast_nonneg _) (show (0:ℝ) ≤ (step.L:ℝ) by exact_mod_cast (Nat.le_of_lt step.hL))
  constructor
  · intro q hq u hNot hstrong p
    by_contra! hn
    obtain ⟨hm,he⟩:=hn
    have hMq:registeredOrdinaryMf S step row (actualOldNativeAffineSignedField432 Ubar h) cut
        p.1.1 q.1.1 (registeredDoubledFace p.1.2 p.2.1)
        (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2≠0:=hm
    have hMP:dist (fine h p.1) (coarse h q.1)≤(cut:ℝ)/(step.L:ℝ)+1:=
      actualOldNativeSignedRegisteredMfRadius432 step hNM S row _ cut _ _ _ _ _ _ h hMq
    have hep:dist (fine h p.1) (fine h u.1)≤(cut:ℝ)/(step.L:ℝ)+1:=by
      by_cases hDirect:p.2.1=0
      · have hu:u=(p.1,p.2.2):=by
          by_contra hne
          apply he
          simp [fineCoef,hDirect,hne]
        rw [hu,dist_self]
        linarith
      · have hEll:(Xh h).ell (p.1,p.2.2) u≠0:=by simpa [fineCoef,hDirect] using he
        have hSup:=actualOldNativeWeakSameCutSupport432 _
          (actualOldNativeAffineSignedField432 Uheld h) cut p.1.1 u.1.1 p.1.2 u.1.2 p.2.2 u.2 hEll
        have hSupR:(nativeSupDist (toNativeSite p.1.1) (toNativeSite u.1.1):ℝ)≤cut:=by exact_mod_cast hSup
        have hpp:=actualOldNativeSignedParentMetric432 step.L step.hL hNM h p.1.1 u.1.1
        have hpd:=div_le_div_of_nonneg_right hSupR (show (0:ℝ) ≤ (step.L:ℝ) by exact_mod_cast (Nat.le_of_lt step.hL))
        exact hpp.trans (by linarith only [hpd])
    have hnear:dist (coarse h q.1) (fine h u.1)≤18*r:=by
      have hh:=dist_triangle (coarse h q.1) (fine h p.1) (fine h u.1)
      rw [dist_comm (coarse h q.1) (fine h p.1)] at hh
      linarith
    apply hNot
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldNativeStrongFineAtInner432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc hSites o A hA hr hδ ht hδsmall hχ hB h (coarse h q.1) u.1
      (Finset.mem_filter.mp hq).2 hstrong (by rw [dist_comm];exact hnear)⟩
  · intro q hq b hNot hstrong
    by_contra hm
    have hn:registeredMn S step row (actualOldNativeAffineSignedField432 V h) (cut/step.L) b q≠0:=hm
    have hd:dist (noise h b.1) (coarse h q.1)≤((cut/step.L:ℕ):ℝ):=
      actualOldNativeSignedSameCoefficientRadius432 _ (actualOldNativeAffineSignedField432 V h)
        (cut/step.L) b.1.1 q.1.1 b.1.2 (registeredDoubledFace q.1.2 q.2.1) b.2 q.2.2 h hn
    have hdiv:((cut/step.L:ℕ):ℝ)≤(cut:ℝ)/(step.L:ℝ):=by
      apply (le_div_iff₀ (show (0:ℝ) < (step.L:ℝ) by exact_mod_cast step.hL)).2
      exact_mod_cast Nat.div_mul_le_self cut step.L
    have hnear:dist (coarse h q.1) (noise h b.1)≤18*r:=by rw [dist_comm]; linarith
    apply hNot
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldNativeStrongNoiseAtInner432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc hSites o A hA hr ht hW hχ hB h b.1 (coarse h q.1)
      (Finset.mem_filter.mp hq).2 hstrong (by rw [dist_comm];exact hnear)⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerSignedAffectedInputPaths432
