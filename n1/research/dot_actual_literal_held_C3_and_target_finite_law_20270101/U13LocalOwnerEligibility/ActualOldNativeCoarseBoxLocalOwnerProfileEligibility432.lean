import ActualOldNativeRawFailedSiteChosenNearFromLocalProfiles432
import ActualOldNativeInstalledOwnerProfile432

/-! Actual local live prerequisites of the original retained owner B.
The exact physical profile bank is installed on the same X and
chosen sectors, with true incident anchors, 300r local mandatory
rules, and exact original raw likelihood. No global sector premise. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.NativeSchwartz
 XuGap.ActualSixPhysicalRows851 XuGap.ActualInnerOwnerRefinement851
 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualChosenSeedSector851
open XuGap.ActualAffectedNativeCoarseSource851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(cut:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q cut
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Bad:Finset Flag)(r:ℝ)
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {hNM:N.val=step.L*M.val}
variable (T0:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "Geo" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T0 axialDecode member decode δF δQ Cn
variable (a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)
variable (p:ℕ)(eP:I≃ActualStationaryRectPoint432 p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=T0.lift i)
include hLift
variable {A H Fr De:Type}[Fintype A][Fintype H][Fintype De]
variable (o:originalFullSeedComponent851 (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r)
variable (fine:H→RegisteredFace N.val→NativeSite M.val)(noise:H→RegisteredBond M.val→NativeSite M.val)
variable (coarse:H→RegisteredFace M.val→NativeSite M.val)(compl:H→RegisteredComplement M.val→NativeSite M.val)
variable (affine:H→A→NativeSite M.val)
variable (D:H→Rows (RegisteredFace N.val) (RegisteredBond M.val) (RegisteredFace M.val) (RegisteredComplement M.val))
variable (w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ)
variable (frozen:Finset Fr)(fsite:Fr→NativeSite M.val)(sg:ℂ)
variable (anchorsDe:De→Finset (NativeSite M.val))(detLog:De→ℂ)
variable (χ rho:ℝ→ℝ)(δ Wth cchart:ℝ)(covered bad:XuGap.ActualFiniteSU2OverlapU01.Site N.val→Bool)(active:Link N.val→Bool)(rlink:Link N.val→ℝ)
local notation "Pr" => ActualOldNativeOwnerProfileKey432 (RegisteredFace N.val) (RegisteredBond M.val) N.val
local notation "anchorsPr" => actualOldNativeOwnerProfileAnchors432 X step.L covered active
local notation "profile" => actualOldNativeOwnerProfileValue432 X χ rho δ Wth cchart Sf Sn covered bad active rlink
local notation "kindPr" => actualOldNativeOwnerProfileKind432

theorem actualOldNativeCoarseBoxLocalOwnerProfileEligibility432
    (hB:actualOldNativePhysicalProfileInstalledOwnerFactor432 S step row v U Ubar W Q cut Sf Sn flag Bad r Geo a b o
      fine noise coarse compl affine D w selected cur mean β frozen fsite sg anchorsDe detLog χ rho δ Wth cchart covered bad active rlink≠0)
    (A0:ActualInnerComponent (generatedSeedSites X step.L flag Sf Sn Bad) r)
    (hAo:A0∈actualInnerOwnersOfFull (generatedSeedSites X step.L flag Sf Sn Bad) r o)
    (K:ℕ)(hp:0<p)(hpn:p≤N.val)(hSize:p≤K*step.L)(hR:((K+2:ℕ):ℝ)≤r)
    (haF:0<δ*(X).t)(hχ:∀z,4≤z→χ z=0)
    (hSmall:96*(p:ℝ)^10*(2*(δ*(X).t))<δF)
    (hr:1≤r)(hcut:((cut/step.L:ℕ):ℝ)+1≤18*r)
    (Aff:Finset (RegisteredFace M.val))
    (hAff:Aff⊆actualOldNativeInnerAssignedFaces432 S step row v U Ubar W Q cut flag Sf Sn Bad r A0):
    ∀q:RegisteredFace M.val×(Fin 2×Fin 3),q.1∈Aff → ∀z:RegisteredFace M.val×Fin 3,coarseCoef X z q≠0 →
      ∀k:Fin 4,let y:=actualOldNativeCoarseBoundaryVertex432 z.1 k
      ¬rawSiteOK432 Geo U y → rawSiteEligible432 Geo U y (a y):=by
  classical
  intro q hq z hz k
  dsimp only
  intro hFail
  let y:=actualOldNativeCoarseBoundaryVertex432 z.1 k
  let x:=toNativeSite q.1.1
  have hq':q.1∈actualOldNativeInnerAssignedFaces432 S step row v U Ubar W Q cut flag Sf Sn Bad r A0:=hAff hq
  have hMask:actualInnerMask (generatedSeedSites X step.L flag Sf Sn Bad) r A0 x=true:=(Finset.mem_filter.mp hq').2
  have hTrans:actualOldNativeCoarseTransportCoef432 S step row v U Ubar W Q cut q z≠0:=by
    rw [actualOldNativeCoarseCoefSame432];exact hz
  have h1:dist x (toNativeSite z.1.1)≤(cut/step.L:ℕ):=by
    change (nativeSupDist x (toNativeSite z.1.1):ℝ)≤((cut/step.L:ℕ):ℝ)
    exact_mod_cast actualOldNativeCoarseTransportSupport432 S step row v U Ubar W Q cut q z hTrans
  have h2:dist (toNativeSite z.1.1) (toNativeSite y)≤2:=by
    change (nativeSupDist (toNativeSite z.1.1) (toNativeSite y):ℝ)≤2
    exact_mod_cast actualOldNativeCoarseVertexNear432 z.1 k
  have hxy:dist (toNativeSite y) x≤297*r:=by
    linarith [dist_triangle x (toNativeSite z.1.1) (toNativeSite y),dist_comm x (toNativeSite y)]
  have hLocal:=(actualOldNativePhysicalOwnerLocalSmallProfiles432 S step row v U Ubar W Q cut Sf Sn flag Bad r Geo a b o
     fine noise coarse compl affine D w selected cur mean β frozen fsite sg anchorsDe detLog χ rho δ Wth cchart covered bad active rlink hB A0 hAo (by linarith) x hMask).1
  have hNear:=actualOldNativeRawFailedSiteChosenNearFromLocalProfiles432 (hNM:=hNM) T0 axialDecode member decode δF δQ Cn S row v U Ubar W Q cut Sf Sn flag Bad r p eP hLift
    K hp hpn hSize hR χ (δ*(X).t) (Wth*(X).t) haF hχ x hLocal hSmall y hxy hFail
  have hLik:=actualOldNativePhysicalInstalledOwnerLikelihoodNonzero432 S step row v U Ubar W Q cut Sf Sn flag Bad r Geo a b o
    fine noise coarse compl affine D w selected cur mean β frozen fsite sg anchorsDe anchorsPr kindPr detLog profile hB
  exact actualOldNativeCoarseBoxOwnerSiteEligibility432 S step row v U Ubar W Q cut Geo a b Sf Sn flag Bad r A0 o hAo hLik hr hcut q hq' z hz k hFail hNear
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCoarseBoxLocalOwnerProfileEligibility432
