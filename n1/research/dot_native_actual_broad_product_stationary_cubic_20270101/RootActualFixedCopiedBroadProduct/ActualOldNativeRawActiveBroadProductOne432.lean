import ActualOldNativeRawActiveBroadProfileOne432
import ActualOldNativeRegisteredSeedRosterFixed432

/-! Product of the literal actual active broad chart profiles is one on the original sector with the fixed copied seed roster. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualReplicaParent851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualChosenSeedSector851
  XuGap.ActualRepairCompactAngle851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance rootBroadProdN432:NeZero N.val:=⟨N.ne_zero⟩
local instance rootBroadProdM432:NeZero M.val:=⟨M.ne_zero⟩
local instance rootBroadProdMetric432:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB Flag:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA]
  [Fintype TagB][Nonempty TagB][Fintype Flag][DecidableEq Flag]
local instance rootBroadProdNonempty432:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:PS M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(V:Config M.val)(a:PS M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
variable (U:Config N.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Q"=>rawPredictor432 G U a b hδQ
local notation "X"=>registeredOrdinaryInput S step row v U Ubar V Q cut
variable (flag:Flag→NativeSite M.val)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset Flag)
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
local notation "sites0"=>generatedSeedSites Xbar step.L flag Sf Sn Bad
variable (r:ℝ)(tag:PS M.val→FrameOrder)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
variable (K:ℕ)(A:ℝ)
local notation "D"=>2*step.L+2*K+2
local notation "δ"=>6*A*(2*((D:ℕ):ℝ)+2)


theorem actualOldNativeRawActiveBroadProductOne432
    (aF aN:ℝ)(haF:0<aF)(haN:0<aN)(χ:ℝ→ℝ)
    (hAF:2*aF≤A)(hAN:2*aN≤A)(hχ:∀z,4≤z→χ z=0)
    (hSector:actualOldNativeOriginalSectorProduct432 S step row v U Ubar V Q cut Sf Sn χ aF aN≠0)
    (hMask:∀f,tree f=true→U f=1)
    (hK:4*step.L≤K)(hL2:2≤step.L)(hPeriod:2*D+2<N.val)
    (hSmall:3*(K:ℝ)*δ<1)(hPass:3*(K:ℝ)*δ<δF)
    (hLift:∀u:I,(canonicalRoute ((T idH).lift u)).length≤K)
    (hPair:∀u w o,(actualOrderedLiftRoute o ((T idH).lift w-(T idH).lift u)).length≤K)
    (hRoot:∀u o,(actualOrderedLiftRoute o ((T idH).lift u)).length≤K)
    (hFineRadius:((3+(2*step.L+2*K+4)/step.L:ℕ):ℝ)≤10*r)
    (hNoiseRadius:(6:ℝ)≤10*r)
    (c:ℝ)(hc:0<c)(hChart:(Real.pi/2)*((8*(step.L:ℝ)+1)*δ+50*(K:ℝ)*δ+A)≤c)
    (hχone:∀x≤1,χ x=1):
    ∏ f:Link N.val,(if actualActiveLink sites0 step.L r tree f=true then
      χ ((angle (U f*(Ubar f)⁻¹)/c)^2) else 1)=1:=by
  classical
  apply Finset.prod_eq_one
  intro f _
  split_ifs with hf
  · let i:ActualOldOrdinaryNativeCol432 N:=(f,0)
    have hSites:generatedSeedSites X step.L flag Sf Sn Bad=sites0:=
      actualOldNativeRegisteredSeedRosterFixed432 S step row v U Ubar Ubar Ubar V Q V Qbar cut cut flag Sf Sn Bad
    have hi:i∈actualOldOrdinaryActiveCols432 N M step.L sites0 r tree:=by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,hf⟩
    have hActive:i∈(actualOldOrdinaryNativeWindows432 N M step.L
        (generatedSeedSites X step.L flag Sf Sn Bad) r tree).active:=by
      rw [hSites]
      exact hi
    exact actualOldNativeRawActiveBroadProfileOne432 (hNM:=hNM) T axialDecode member decode
      δF δQ Cn V a b hδQ S row v cut U flag Sf Sn Bad r tag i K A
      aF aN haF haN χ hAF hAN hχ hActive hSector hMask hK hL2 hPeriod hSmall hPass
      hLift hPair hRoot hFineRadius hNoiseRadius c hc hChart hχone
  · rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawActiveBroadProductOne432
