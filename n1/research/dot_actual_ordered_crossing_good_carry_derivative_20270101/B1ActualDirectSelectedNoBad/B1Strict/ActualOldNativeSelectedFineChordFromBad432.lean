import ActualOldNativeOutputBadClearance432
import ActualOldNativeAffineSignedPlaquetteChord432
import ActualPaperSelectedFineSeedClearance432
import OriginalActualReplicaPlaquetteRebound851
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualReplicaPlaquette851
open XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualReplicaParent851
  XuGap.ActualNativeQuaternionChord851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualPhysicalFlatSymbolEntry851
noncomputable section
variable {N M:ℕ+}
local instance b1FineTCN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1FineTCM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1FineTCMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (U:Config N.val)(Q:Config M.val)(cut:ℕ)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "X"=>registeredOrdinaryInput S step row v U Ubar V Q cut
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset (NativeSite M.val))
local notation "sites"=>generatedSeedSites X step.L id Sf Sn Bad

include hNM in
theorem actualOldNativeSignedLowerParentNear432(h:ActualOldNativeAffineChannel432)
    (x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(i j:Fin 4):
    dist (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h x))
      (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedLower432 h x i j))≤2:=by
  let y:=actualOldNativeAffineSignedSite432 h x
  let z:=if h.2 i then y else retreat y (h.1 i)
  have h1:dist (nativeCenteredParent (m:=M.val) step.L y) (nativeCenteredParent (m:=M.val) step.L z)≤1:=by
    by_cases hi:h.2 i=true
    · simp [z,hi]
    · simpa [z,hi,stepEnd] using actualOldNativeParentStepDist432 step.L hNM y (.inr (h.1 i))
  have h2:dist (nativeCenteredParent (m:=M.val) step.L z)
      (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedLower432 h x i j))≤1:=by
    by_cases hj:h.2 j=true
    · simp [actualOldNativeAffineSignedLower432,z,y,hj]
    · simpa [actualOldNativeAffineSignedLower432,z,y,hj,stepEnd] using
        actualOldNativeParentStepDist432 step.L hNM z (.inr (h.1 j))
  exact (dist_triangle _ _ _).trans (by linarith)

include T hNM in
theorem actualOldNativeSelectedFineChordFromBad432
    (r:ℝ)(tree:Link N.val→Bool)(h:H)(f:RegisteredFace N.val)
    (hsel:actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut h f=true)
    (hBad:Bad=actualOldNativeOutputBadSites432 S step row v U Ubar V Q cut)
    (htc:0≤v.tc)
    (hRadius:(cut:ℝ)/(step.L:ℝ)+3≤10*r-((cut+4:ℕ):ℝ)/(step.L:ℝ)-2)
    (g:RegisteredFace N.val)(hg:g∈actualOldNativeAffineReachedFineFaces432 cut f):
    chord (plaquetteGroup (actualOldNativeAffineSignedField432 Ubar h) g.1
      (orderedFaceAxis g.2 0) (orderedFaceAxis g.2 1))≤v.tc:=by
  classical
  let i:=orderedFaceAxis g.2 0
  let j:=orderedFaceAxis g.2 1
  let lower:=actualOldNativeAffineSignedLower432 h g.1 i j
  have hfg:actualOldNativeReach432 f.1 g.1 cut:=by
    unfold actualOldNativeAffineReachedFineFaces432 at hg
    rcases Finset.mem_insert.mp hg with hgf|hgf
    · subst g;exact ⟨[],by simp,rfl⟩
    · obtain ⟨z,hz,hend⟩:=(Finset.mem_filter.mp hgf).2
      exact ⟨canonicalRoute (boundedLiftVector cut z),hz,hend⟩
  have hsup:=actualOldNativePhysicalReachSup432 f.1 g.1 cut hfg
  have hreach:=actualOldNativeSignedParentMetric432 step.L step.hL hNM h f.1 g.1
  have hsupR:(nativeSupDist (toNativeSite f.1) (toNativeSite g.1):ℝ)≤cut:=by exact_mod_cast hsup
  have hnear:dist (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h f.1))
      (nativeCenteredParent (m:=M.val) step.L lower)≤(cut:ℝ)/(step.L:ℝ)+3:=by
    have hsdiv:(nativeSupDist (toNativeSite f.1) (toNativeSite g.1):ℝ)/(step.L:ℝ)≤(cut:ℝ)/(step.L:ℝ):=
      div_le_div_of_nonneg_right hsupR (by positivity)
    have h1:dist (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h f.1))
        (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h g.1))≤(cut:ℝ)/(step.L:ℝ)+1:=
      hreach.trans (by linarith)
    have h2:=actualOldNativeSignedLowerParentNear432 (step:=step) (hNM:=hNM) h g.1 i j
    exact (dist_triangle _ _ _).trans (by linarith)
  let q:=physicalParent (m:=M.val) step.L lower
  have hq:toNativeSite q=nativeCenteredParent (m:=M.val) step.L lower:=by
    funext k;exact fromNativeSiteCoord _ k
  have hfar:∀s:actualChosenSeeds Sf Sn Bad,∀y∈sites s,(0:ℝ)<dist (toNativeSite q) y:=by
    intro s y hy
    have h:=actualPaperSelectedFineLocalBallSeedClearance432 (hNM:=hNM) sites r tree cut h f hsel
      (toNativeSite q) ((cut:ℝ)/(step.L:ℝ)+3) (by rw [hq];exact hnear) s y hy
    linarith
  have hface:=actualOldNativeOutputBadCoarseBall432 S step row v U Ubar V Q cut Sf Sn Bad hBad
    (toNativeSite q) 0 htc hfar q (by rw [dist_self]) (h.1 i) (h.1 j)
  rw [actualOldNativeAffineSignedPlaquetteChord432]
  by_cases hij:h.1 i=h.1 j
  · rw [hij,actualOldNativePlaquetteRepeated432]
    have h1:chord (1:SU2)=0:=by rw [←chordEuclidean,sub_self,norm_zero]
    simpa [h1] using htc
  · rw [centeredReplicaPlaquette step.L hNM V lower (h.1 i) (h.1 j) hij]
    split
    · exact hface
    · have h1:chord (1:SU2)=0:=by rw [←chordEuclidean,sub_self,norm_zero]
      simpa [h1] using htc

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedLowerParentNear432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedFineChordFromBad432
