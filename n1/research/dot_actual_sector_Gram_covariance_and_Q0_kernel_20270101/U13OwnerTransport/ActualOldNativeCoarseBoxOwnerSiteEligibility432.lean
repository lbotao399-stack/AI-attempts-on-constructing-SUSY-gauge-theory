import ActualOldNativeLocalH1OwnSite432
import ActualOldNativeRawReverseLikelihoodLaw432
import ActualOldNativeCoarseBoxAbsolutePrice432
/-! Actual nonzero local full-owner likelihood supplies the selected
axial-tag eligibility at the four transported corners, given the
original nearby chosen-seed witness for a failed raw site. -/
noncomputable section
set_option maxHeartbeats 800000

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualInnerOwnerRefinement851
  XuGap.ActualChosenSeedSector851 XuGap.NativeSchwartz
  XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualAffectedNativeCoarseSource851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "C" => RegisteredFace M.val
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
theorem actualOldNativeCoarseVertexNear432(q:C)(k:Fin 4):
    nativeSupDist (toNativeSite q.1) (toNativeSite (actualOldNativeCoarseBoundaryVertex432 q k))≤2:=by
  fin_cases k
  · simp [actualOldNativeCoarseBoundaryVertex432,nativeSupSelf]
  · have hh:=actualOldNativeWeakEndpointRadius432 q.1 [(.inl (orderedFaceAxis q.2 0))]
    simp only [List.length_cons,List.length_nil] at hh
    exact (by simpa [actualOldNativeCoarseBoundaryVertex432,endSigned,stepEnd] using hh : _≤1).trans (by decide)
  · simpa [actualOldNativeCoarseBoundaryVertex432,endSigned,stepEnd] using
      actualOldNativeWeakEndpointRadius432 q.1 [(.inl (orderedFaceAxis q.2 0)),(.inl (orderedFaceAxis q.2 1))]
  · have hh:=actualOldNativeWeakEndpointRadius432 q.1 [(.inl (orderedFaceAxis q.2 1))]
    simp only [List.length_cons,List.length_nil] at hh
    exact (by simpa [actualOldNativeCoarseBoundaryVertex432,endSigned,stepEnd] using hh : _≤1).trans (by decide)

variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(cut:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q cut
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (Geo : XuGap.ActualOldReverseRawTaggedPredictor432.RawPredictorGeometry (n:=N.val) (m:=M.val) (Patch:=Patch) (Order:=Order) (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val)){Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Bad:Finset Flag)(r:ℝ)
include Sf Sn
theorem actualOldNativeCoarseBoxOwnerSiteEligibility432
    (A:ActualInnerComponent (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r)(o:originalFullSeedComponent851 (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r)
    (hA:A∈actualInnerOwnersOfFull (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r o)
    (hN:(∏l∈actualOldNativeGeneratedLikelihoodRows432 (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r o,(actualOldNativeRawReverseLikelihoodKey432 Geo U a b l:ℂ))≠0)
    (hr:1≤r)(hcut:((cut/step.L:ℕ):ℝ)+1≤18*r)
    (q:C×(Fin 2×Fin 3))
    (hq:q.1∈actualOldNativeInnerAssignedFaces432 S step row v U Ubar W Q cut flag Sf Sn Bad r A)
    (z:C×Fin 3)(hz:coarseCoef X z q≠0)
    (k:Fin 4)(hFail:¬rawSiteOK432 Geo U (actualOldNativeCoarseBoundaryVertex432 z.1 k))
    (hNear:∃ s,∃ w∈(generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) s,dist (toNativeSite (actualOldNativeCoarseBoundaryVertex432 z.1 k)) w≤r):
    rawSiteEligible432 Geo U (actualOldNativeCoarseBoundaryVertex432 z.1 k)
      (a (actualOldNativeCoarseBoundaryVertex432 z.1 k)):=by
  classical
  let y:=actualOldNativeCoarseBoundaryVertex432 z.1 k
  have hMask:actualInnerMask (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r A (toNativeSite q.1.1)=true:=(Finset.mem_filter.mp hq).2
  have hTrans:actualOldNativeCoarseTransportCoef432 S step row v U Ubar W Q cut q z≠0:=by
    rw [actualOldNativeCoarseCoefSame432];exact hz
  have h1:dist (toNativeSite q.1.1) (toNativeSite z.1.1)≤(cut/step.L:ℕ):=by
    change (nativeSupDist (toNativeSite q.1.1) (toNativeSite z.1.1):ℝ)≤((cut/step.L:ℕ):ℝ)
    exact_mod_cast actualOldNativeCoarseTransportSupport432 S step row v U Ubar W Q cut q z hTrans
  have h2:dist (toNativeSite z.1.1) (toNativeSite y)≤2:=by
    change (nativeSupDist (toNativeSite z.1.1) (toNativeSite y):ℝ)≤2
    exact_mod_cast actualOldNativeCoarseVertexNear432 z.1 k
  have hxy:dist (toNativeSite q.1.1) (toNativeSite y)≤497*r:=by
    linarith [dist_triangle (toNativeSite q.1.1) (toNativeSite z.1.1) (toNativeSite y)]
  obtain ⟨s,w,hw,hs⟩:=hNear
  have hy:=actualOldNativeLocalH1OwnSite432 (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r A o (by linarith) hA (toNativeSite q.1.1) y hMask s w hw hs hxy
  exact actualOldNativeRawLikelihoodKeyComplexProductEligible432 Geo U a b _ hN y hy hFail
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCoarseVertexNear432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCoarseBoxOwnerSiteEligibility432
