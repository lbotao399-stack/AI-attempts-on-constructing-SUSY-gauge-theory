import ActualOldNativeRawFailedSiteChosenNearFromLocalProfiles432
import ActualOldNativeLocalH1OwnSite432
import ActualOldNativeRawReverseLikelihoodLaw432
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
open XuGap.ActualReplicaPlaquette851 XuGap.NativeSchwartz
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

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
/-- Small actual owner client: a true local profile supplies one nearby
chosen seed, hence the original mandatory likelihood key in the same
full owner. No global sector profile or global predictor eligibility. -/
theorem actualOldNativeLocalEligibleFromProfiles432
    (K:ℕ)(hp:0<p)(hpn:p≤N.val)(hSize:p≤K*step.L)(hR:((K+2:ℕ):ℝ)≤r)
    (χ:ℝ→ℝ)(aF aN:ℝ)(haF:0<aF)(hχ:∀z,4≤z→χ z=0)
    (A:ActualInnerComponent (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r)
    (o:originalFullSeedComponent851 (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r)
    (hAo:A∈actualInnerOwnersOfFull (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r o)
    (hr:0≤r)(x:NativeSite M.val)
    (hx:actualInnerMask (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r A x=true)
    (hLocal:∀f:RegisteredFace N.val,∀z∈physicalFineIncident X step.L f,dist z x≤298*r →
      f∉Sf → χ ((chord ((X).fineGroup f)/aF)^2)≠0)
    (hSmall:96*(p:ℝ)^10*(2*aF)<δF)
    (a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)
    (hN:(∏l∈actualOldNativeGeneratedLikelihoodRows432 (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r o,
      (actualOldNativeRawReverseLikelihoodKey432 G U a b l:ℂ))≠0)
    (y:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(hxy:dist (toNativeSite y) x≤297*r)(hFail:¬rawSiteOK432 G U y):
    rawSiteEligible432 G U y (a y):=by
  obtain ⟨s0,z,hz,hy⟩:=actualOldNativeRawFailedSiteChosenNearFromLocalProfiles432 (hNM:=hNM) T
    axialDecode member decode δF δQ Cn S row v U Ubar W Q cut Sf Sn flag Bad r p eP hLift
    K hp hpn hSize hR χ aF aN haF hχ x hLocal hSmall y hxy hFail
  have hkey:=actualOldNativeLocalH1OwnSite432 (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r A o hr hAo x y hx s0 z hz hy
    (by rw [dist_comm];linarith)
  exact actualOldNativeRawLikelihoodKeyComplexProductEligible432 G U a b _ hN y hkey hFail
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalEligibleFromProfiles432
