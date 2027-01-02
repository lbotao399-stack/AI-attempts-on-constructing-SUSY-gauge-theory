import ActualOldNativeSignedFlagIncidenceOwn432
import ActualOldNativeOutputBadClearance432
import ActualOldNativeSignedOwnerAnchorIncidence432
import ActualOldNativeH200NearSeedInner432
import ActualOldNativeAllChannelHeldEnergyBank432
import ActualOldNativeMandatoryProfileAnchorDiameter432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualInnerOwnerRefinement851 XuGap.ActualInnerUnionReserve851 XuGap.ActualCompulsoryOwnerFinal851 XuGap.ActualSelectedEnergyRoster851 XuGap.NativeSchwartz
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootSeedSameSitesFlagN20270102 : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedSameSitesFlagM20270102 : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedSameSitesFlagMetric20270102 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(Ubar:Config N.val)(V Qbar:Config M.val)(cut:ℕ)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
variable (Bad:Finset (NativeSite M.val))

local notation "Seed"=>actualChosenSeeds Sf Sn Bad

variable (sites0:↥(actualChosenSeeds Sf Sn Bad)→Finset (NativeSite M.val))
theorem actualOldNativeSignedFlagIncidenceOwnSameSites432(hBadEq:Bad=actualOldNativeOutputBadSites432 S step row v Ubar Ubar V Qbar cut)(hSites:sites0=generatedSeedSites Xbar step.L (id:NativeSite M.val→NativeSite M.val) Sf Sn Bad)(r:ℝ)(hr:1≤r)
    (A:ActualInnerComponent sites0 r)(h:ActualOldNativeAffineChannel432)(x:NativeSite M.val)
    (hx:x∈Bad)(hxInner:actualInnerMask sites0 r A x=true):
    ∃ q:RegisteredFace M.val,
      actualInnerMask sites0 r A (actualOldNativeOwnerCoarseAnchor432 h q)=true ∧
      v.tc<chord (plaquetteGroup (actualOldNativeAffineSignedField432 V h) q.1
        (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1)) ∧
      x∈actualOldNativeCoarseFaceIncident432 (actualOldNativeAffineRegisteredFaceEquiv432 h q) ∧
      dist x (actualOldNativeOwnerCoarseAnchor432 h q)≤4:=by
  classical
  have hBad:=hx
  rw [hBadEq] at hBad
  unfold actualOldNativeOutputBadSites432 at hBad
  obtain ⟨f,hf,hxInc⟩:=Finset.mem_biUnion.mp hBad
  have hfStrong:v.tc<chord ((Xbar).coarseGroup f):=(Finset.mem_filter.mp hf).2
  have hxI:x∈actualOldNativeCoarseFaceIncident432 f:=hxInc
  let q:RegisteredFace M.val:=(actualOldNativeAffineRegisteredFaceEquiv432 h).symm f
  have hqphys:actualOldNativeAffineRegisteredFaceEquiv432 h q=f:=Equiv.apply_symm_apply _ _
  let y:=toNativeSite (actualOldNativeAffineSignedSite432 h q.1)
  have hco:=actualOldNativeAffineRegisteredFaceCorner432 h q
  change actualOldNativeAffineSignedSite432 h q.1∈
    ({(actualOldNativeAffineRegisteredFaceEquiv432 h q).1,
      advance (actualOldNativeAffineRegisteredFaceEquiv432 h q).1 (orderedFaceAxis (actualOldNativeAffineRegisteredFaceEquiv432 h q).2 0),
      advance (actualOldNativeAffineRegisteredFaceEquiv432 h q).1 (orderedFaceAxis (actualOldNativeAffineRegisteredFaceEquiv432 h q).2 1),
      advance (advance (actualOldNativeAffineRegisteredFaceEquiv432 h q).1 (orderedFaceAxis (actualOldNativeAffineRegisteredFaceEquiv432 h q).2 0))
        (orderedFaceAxis (actualOldNativeAffineRegisteredFaceEquiv432 h q).2 1)}:Finset (Site M.val)) at hco
  rw [hqphys] at hco
  have hyI:y∈actualOldNativeCoarseFaceIncident432 f:=by
    simp only [actualOldNativeCoarseFaceIncident432,Finset.mem_insert,Finset.mem_singleton] at hco ⊢
    rcases hco with he|he|he|he
    · exact Or.inl (congrArg toNativeSite he)
    · exact Or.inr (Or.inl (congrArg toNativeSite he))
    · exact Or.inr (Or.inr (Or.inl (congrArg toNativeSite he)))
    · exact Or.inr (Or.inr (Or.inr (congrArg toNativeSite he)))
  have hxy:dist x y≤4:=by
    have hx2:=actualOldNativeCoarseFaceIncidentDist432 f x hxI
    have hy2:=actualOldNativeCoarseFaceIncidentDist432 f y hyI
    linarith [dist_triangle x (toNativeSite f.1) y,dist_comm x (toNativeSite f.1)]
  have hyBad:y∈Bad:=by
    rw [hBadEq]
    unfold actualOldNativeOutputBadSites432
    exact Finset.mem_biUnion.mpr ⟨f,hf,hyI⟩
  let sq:Seed:=⟨.inr (.inr y),by simp [actualChosenSeeds,hyBad]⟩
  have hySeed:y∈sites0 sq:=by
    rw [hSites]
    change y∈({y}:Finset (NativeSite M.val));simp
  obtain ⟨s,hs,z,hz,hxz⟩:=(actualInnerMaskMem sites0 r A x).mp hxInner
  have hSame:actualInnerOwner sites0 r s=actualInnerOwner sites0 r sq:=by
    by_cases he:s=sq
    · rw [he]
    · apply SimpleGraph.ConnectedComponent.eq.mpr
      apply SimpleGraph.Adj.reachable
      exact ⟨he,z,hz,y,hySeed,by linarith [dist_triangle z x y,dist_comm z x]⟩
  have hyInner:actualInnerMask sites0 r A y=true:=(actualInnerMaskMem sites0 r A y).mpr
    ⟨sq,hSame.symm.trans hs,y,hySeed,by rw [dist_self];linarith⟩
  have hc:=actualOldNativeAffineRegisteredFaceChord432 h V q
  have hqStrong:v.tc<chord (plaquetteGroup (actualOldNativeAffineSignedField432 V h) q.1
      (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1)):=by
    change chord (plaquetteGroup (actualOldNativeAffineSignedField432 V h) q.1
      (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))=
      chord (plaquetteGroup V (actualOldNativeAffineRegisteredFaceEquiv432 h q).1
        (orderedFaceAxis (actualOldNativeAffineRegisteredFaceEquiv432 h q).2 0)
        (orderedFaceAxis (actualOldNativeAffineRegisteredFaceEquiv432 h q).2 1)) at hc
    rw [hc,hqphys]
    exact hfStrong
  exact ⟨q,hyInner,hqStrong,by rw [hqphys]; exact hxI,hxy⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedFlagIncidenceOwnSameSites432
