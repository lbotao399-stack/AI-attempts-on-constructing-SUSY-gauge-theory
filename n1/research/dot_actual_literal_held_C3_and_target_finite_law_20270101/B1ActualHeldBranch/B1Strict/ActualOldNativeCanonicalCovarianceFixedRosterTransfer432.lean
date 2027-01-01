import ActualOldNativeCanonicalARegisteredSeedRosterEq432
import ActualOldNativeCanonicalCovarianceLargeWindow432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {N M:ℕ+}
local instance b1FixedN23 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1FixedM23 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1FixedMetric23 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1FixedNonempty23 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:PS M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:PS M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Qbar"=>rawPredictor432 G Ubar a β hδQ
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset Flag)
local notation "sites0"=>generatedSeedSites Xbar step.L flag Sf Sn Bad
variable (tag:PS M.val→FrameOrder)(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A0"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
variable (U:Config N.val)
local notation "Q"=>rawPredictor432 G U a β hδQ
local notation "X"=>registeredOrdinaryInput S step row v U Ubar V Q cut
local notation "sites"=>generatedSeedSites X step.L flag Sf Sn Bad
local notation "A"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "Win0"=>actualOldOrdinaryNativeWindows432 N M step.L sites0 r tree

theorem actualOldNativeCanonicalCovarianceFixedRosterTransfer432
    (hCov:((Win).cov A).PosDef):((Win0).cov A0).PosDef:=by
  have he:=actualOldNativeCanonicalARegisteredSeedRosterEq432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a β hδQ steps row v cut flag Sf Sn Bad tag r UF dchart cfrozen χfrozen U
  let P := fun (ss : ↥(actualChosenSeeds Sf Sn Bad) → Finset (NativeSite M.val))
    (aa : Rows (ActualOldOrdinaryNativeCol432 N) (ActualOldNativeAllChannelInputRow432 N M)) =>
      ((actualOldOrdinaryNativeWindows432 N M step.L ss r tree).cov aa).PosDef
  exact Eq.mp (congrArg₂ P he.1 he.2) hCov
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalCovarianceFixedRosterTransfer432
