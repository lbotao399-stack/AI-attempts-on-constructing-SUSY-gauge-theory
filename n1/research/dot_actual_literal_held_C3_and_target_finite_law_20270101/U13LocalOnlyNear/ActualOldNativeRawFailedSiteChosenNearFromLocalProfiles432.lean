import ActualOldNativeInstalledOwnerProfilePhysical432
import ActualOldNativeRectWeakRawSiteOK432
import ActualOldNativeCoarseBoxOwnerSiteEligibility432
import ActualOldNativeAffectedSectorProfile432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualReplicaParent851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeQuaternionChord851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualChosenSeedSector851 XuGap.ActualInnerOwnerRefinement851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualRepairPathCompatibility851
open XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualReplicaPlaquette851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000

variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=It))
local notation "Lift" => T.lift
local notation "Box" => (Fin 4→Fin step.L)
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→It×FrameOrder)
variable (member:Link M.val→TagB→It)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn


local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(cut:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q cut
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val)){Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Bad:Finset Flag)(r:ℝ)
variable (p:ℕ)(eP:It≃ActualStationaryRectPoint432 p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=T.lift i)
include hLift
include Sf Sn
theorem actualOldNativeRawFailedSiteChosenNearFromLocalProfiles432
    (K:ℕ)(hp:0<p)(hpn:p≤N.val)(hSize:p≤K*step.L)(hR:((K+2:ℕ):ℝ)≤r)
    (χ:ℝ→ℝ)(aF aN:ℝ)(haF:0<aF)(hχ:∀z,4≤z→χ z=0)
    (x:NativeSite M.val)
    (hLocal:∀f:RegisteredFace N.val,∀z∈physicalFineIncident X step.L f,dist z x≤298*r →
      f∉Sf → χ ((chord ((X).fineGroup f)/aF)^2)≠0)
    (hSmall:96*(p:ℝ)^10*(2*aF)<δF)
    (y:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(hxy:dist (toNativeSite y) x≤297*r)(hFail:¬rawSiteOK432 G U y):
    ∃s,∃ w∈(generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) s,dist (toNativeSite y) w≤r:=by
  classical
  by_contra hn
  have hFace:∀f:ActualOldRectInternalSortedFace432 p,
      chord (plaquetteGroup U (actualOldFramePatchSite432
        (fineCenter step.L step.hL hNM y) p f.val.1) f.val.2.1 f.val.2.2)≤2*aF:=by
    intro f
    let q:=actualOldRectInternalFaceRead432 (fineCenter step.L step.hL hNM y) p f
    let z:=nativeCenteredParent (m:=M.val) step.L q.1
    have hbox:nativeSupDist z (toNativeSite y)≤K+2:=
      actualOldCoarseBoxParentRadius432 step.L p K step.hL hNM hSize y f.val.1
    have hdist:dist (toNativeSite y) z≤r:=by
      rw [dist_comm]
      change (nativeSupDist z (toNativeSite y):ℝ)≤r
      exact (by exact_mod_cast hbox : _≤((K+2:ℕ):ℝ)).trans hR
    have hzlocal:dist z x≤298*r:=by
      linarith [dist_triangle z (toNativeSite y) x,dist_comm z (toNativeSite y)]
    have hzincident:z∈physicalFineIncident X step.L q:=Finset.mem_insert_self _ _
    have hnot:q∉Sf:=by
      intro hs
      let seed:=actualOldNativeInnerFineSeed432 Sf Sn Bad q hs
      have hz:z∈(generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) seed:=by
        change z∈physicalFineIncident X step.L q
        exact Finset.mem_insert_self _ _
      exact hn ⟨seed,z,hz,hdist⟩
    have hb:chord ((X).fineGroup q)≤2*aF:=by
      by_contra he
      exact hLocal q z hzincident hzlocal hnot (actualOldNativeMandatoryVeryLarge432 χ aF (2*aF) _ haF le_rfl hχ (lt_of_not_ge he))
    simpa [q,actualOldRectInternalFaceRead432,Input.fineGroup,registeredOrdinaryInput,actualOldSortedFacePlaneAxis432] using hb
  exact hFail (actualOldNativeRawSharedWeakSiteOK432 (hNM:=hNM) T axialDecode member decode δF δQ Cn p eP hLift hp hpn U y (2*aF) (by positivity) hSmall hFace)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawFailedSiteChosenNearFromLocalProfiles432
