import ActualOldNativeRatioSparseGramCov432
import ActualOldNativeCanonicalPhysicalRowOutsideCoherent432
import ActualOldNativeAllChannelDQCanonicalRadius432
import ActualOldNativeSelectedPhysicalFloorFromGatedIdentityRows432
import ActualOldNativeSameBorelSelectedDQReentry432
import ActualOldNativePhysicalRowReadSupport432
import ActualOldBareHistoryDefinitionCore432
import ActualOldRegisteredOrdinaryInputCoreUnified432

/-! Native literal formula of the original old copied-field all-channel
affine producer. Same old corrected history, same registeredOrdinaryInput,
same Ubar, one weight √(1/384), actual physical signed column pull, original
right-trivial DQ, original pulled offset and frozen coordinate fold.
The signed geometry per h is an explicit original registration input.
The exact old Paper source-coimport/reindex remains separate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
open XuGap.ActualRepairCompatiblePair851 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeSignedPathStokes948
noncomputable section
variable {N M:ℕ+}
local instance b1CanonicalRatioSupportN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1CanonicalRatioSupportM : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1CanonicalRatioSupportNonempty : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cut:ℕ)





variable {Seed:Type}[Fintype Seed]
local instance b1CanonicalRatioSupportMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "D"=>actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "cd"=>row.cdfine
local notation "κ"=>step.κ


variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree
local notation "af"=>actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen v.t χfrozen

local notation "A"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen

/-- Actual original selected Gram, matched own-window covariance and
ratio defect have finite geometric radii on the same physical columns.
The support comes from entire actual row read rosters, not numerical
nonzeroness or an independently fitted covariance. -/
theorem actualOldNativeCanonicalRatioPhysicalSupports432(P:ℕ)
    (hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))(hr:0≤r):
    let B:=actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P
    let GG:=fullSelectedGram Win A
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) step.L r
    let d:=actualOldNativeColumnDist432 N M step.L
    0≤B∧(∀i j:Col,2*B<d i j→GG i j=0)∧
      (∀i j:Col,r/10+2<d i j→actualSymCovariance GG O i j=0)∧
      (∀i j:Col,2*B+(r/10+2)<d i j→(GG*actualSymCovariance GG O-1) i j=0):=by
  intro B GG O d
  have hB:0≤B:=by
    unfold B actualOldNativeCanonicalRowSupportRadius432
    apply le_trans _ (le_max_left _ _)
    positivity
  have hL:∀rr q,B<dist (actualOldNativeAllChannelRowAnchor432 N M step.L rr)
      (actualOldNativePhysicalColumnAnchor432 N M step.L q)→(A).L rr q=0:=
    fun rr q h=>actualOldNativeCanonicalRowOutsideRadius432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ
      steps row v cut sites r tag UF dchart cfrozen χfrozen P hLift rr q h
  have hG:∀i j:Col,2*B<d i j→GG i j=0:=fun i j h=>
    actualOldNativeFullGramSparse432 Win A (actualOldNativeAllChannelRowAnchor432 N M step.L)
      (actualOldNativePhysicalColumnAnchor432 N M step.L) B hB hL i j h
  exact ⟨hB,hG,fun i j h=>actualOldNativePhysicalSymCovSparse432 N M step.L step.hL hNM r hr GG i j h,
    fun i j h=>actualOldNativePhysicalRatioESparse432 N M step.L step.hL hNM r hr GG B hB hG i j h⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRatioPhysicalSupports432
