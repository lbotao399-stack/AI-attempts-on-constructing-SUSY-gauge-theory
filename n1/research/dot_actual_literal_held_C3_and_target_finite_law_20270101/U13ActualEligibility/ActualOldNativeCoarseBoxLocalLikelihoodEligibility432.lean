import ActualOldNativeRawFailedSiteChosenNear432
import ActualOldNativeCoarseBoxOwnerSiteEligibility432
import ActualOldNativeAffectedSectorProfile432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualReplicaParent851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeQuaternionChord851
open XuGap.NativeSchwartz XuGap.ActualAffectedNativeCoarseSource851 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualChosenSeedSector851 XuGap.ActualInnerOwnerRefinement851 XuGap.ActualU1GaugeAdmissionU01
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
local notation "C" => RegisteredFace M.val
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val)){Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Bad:Finset Flag)(r:ℝ)
variable (p:ℕ)(eP:It≃ActualStationaryRectPoint432 p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=T.lift i)
include hLift

include Sf Sn
theorem actualOldNativeCoarseBoxLocalLikelihoodEligibility432
    (K:ℕ)(hp:0<p)(hpn:p≤N.val)(hSize:p≤K*step.L)(hR:((K+2:ℕ):ℝ)≤r)
    (χ:ℝ→ℝ)(aF aN:ℝ)(haF:0<aF)(hχ:∀z,4≤z→χ z=0)
    (hLive:actualOldNativeOriginalSectorProduct432 S step row v U Ubar W Q cut Sf Sn χ aF aN≠0)
    (hSmall:96*(p:ℝ)^10*(2*aF)<δF)
    (A:ActualInnerComponent (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r)(o:originalFullSeedComponent851 (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r)
    (hA:A∈actualInnerOwnersOfFull (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r o)
    (a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)
    (hN:(∏l∈actualOldNativeGeneratedLikelihoodRows432 (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r o,(actualOldNativeRawReverseLikelihoodKey432 G U a b l:ℂ))≠0)
    (hr:1≤r)(hcut:((cut/step.L:ℕ):ℝ)+1≤18*r)
    (Aff:Finset C)(hAff:Aff⊆actualOldNativeInnerAssignedFaces432 S step row v U Ubar W Q cut flag Sf Sn Bad r A):
    ∀q:C×(Fin 2×Fin 3),q.1∈Aff → ∀z:C×Fin 3,coarseCoef X z q≠0 → 
      ∀k:Fin 4,let y:=actualOldNativeCoarseBoundaryVertex432 z.1 k
      ¬rawSiteOK432 G U y → rawSiteEligible432 G U y (a y):=by
  intro q hq z hz k
  dsimp only
  intro hFail
  exact actualOldNativeCoarseBoxOwnerSiteEligibility432 S step row v U Ubar W Q cut G a b Sf Sn flag Bad r A o hA hN hr hcut q (hAff hq) z hz k hFail
    (actualOldNativeRawFailedSiteChosenNear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn S row v U Ubar W Q cut Sf Sn flag Bad r p eP hLift K hp hpn hSize hR χ aF aN haF hχ hLive hSmall _ hFail)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCoarseBoxLocalLikelihoodEligibility432
