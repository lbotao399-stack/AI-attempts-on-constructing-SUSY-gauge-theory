import ActualOldNativeCanonicalRatioPhysicalSupports432
import ActualOldNativeRatioLinearFormulaLocal432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualSelectedWindowMean851 XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
open XuGap.ActualRepairCompatiblePair851 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeSignedPathStokes948
noncomputable section
variable {N M:ℕ+}
local instance b1CanonicalRatioFormulaN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1CanonicalRatioFormulaM : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1CanonicalRatioFormulaNonempty : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cut:ℕ)





variable {Seed:Type}[Fintype Seed]
local instance b1CanonicalRatioFormulaMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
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

variable (T':H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V':Config M.val)(UF':Config N.val)
local notation "AAnew"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T' V' axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag UF' dchart cfrozen χfrozen

/-- Formula locality for the actual original complete canonical ratio E and
linear residual, fixed generated sites/tree and own midpoint geometry.
The row equality input is on complete original local rows, not only rows
evaluated nonzero. Both true hLift support bounds are separately paid. -/
theorem actualOldNativeCanonicalRatioFormulaLocal432(P:ℕ)
    (hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))(hLift':∀h i k,|(T' h).lift i k|≤(P:ℤ))(hr:0≤r)
    (i j:Col):
    let B:=actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P
    let S:=r/10+2
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) step.L r
    let GG0:=fullSelectedGram Win A
    let GG1:=fullSelectedGram Win AAnew
    let g:=fullSelectedSource Win A
    let g':=fullSelectedSource Win AAnew
    let x:=actualOldNativePhysicalColumnAnchor432 N M step.L
    let y:=actualOldNativeAllChannelRowAnchor432 N M step.L
    (((∀rr p,dist (x j) (y rr)≤3*B+2*S→dist (x j) (x p)≤2*B+2*S→(A).L rr p=(AAnew).L rr p)→
      (GG0*actualSymCovariance GG0 O-1) i j=(GG1*actualSymCovariance GG1 O-1) i j)∧
     ((∀rr p,dist (x i) (y rr)≤3*B+S→dist (x i) (x p)≤2*B+S→(A).L rr p=(AAnew).L rr p)→
      (∀rr,dist (x i) (y rr)≤3*B+S→(A).f rr=(AAnew).f rr)→
      (GG0*ᵥactualFullMean GG0 O g+g) i=(GG1*ᵥactualFullMean GG1 O g'+g') i)):=by
  intro B S O GG0 GG1 g g' x y
  have hB:0≤B:=by
    unfold B actualOldNativeCanonicalRowSupportRadius432
    apply le_trans _ (le_max_left _ _)
    positivity
  have hS:0≤S:=by unfold S;linarith
  have hO:∀i j:Col,j∈O.patch i→dist (x i) (x j)≤S:=
    fun i j hj=>actualOldNativeOwnWindowInterior432 N M step.L step.hL hNM r hr i j hj
  have hA:∀rr q,B<dist (y rr) (x q)→(A).L rr q=0:=
    fun rr q h=>actualOldNativeCanonicalRowOutsideRadius432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ
      steps row v cut sites r tag UF dchart cfrozen χfrozen P hLift rr q h
  have hA':∀rr q,B<dist (y rr) (x q)→(AAnew).L rr q=0:=
    fun rr q h=>actualOldNativeCanonicalRowOutsideRadius432 (hNM:=hNM) T' V' axialDecode member decode δF δQ Cn a b hδQ
      steps row v cut sites r tag UF' dchart cfrozen χfrozen P hLift' rr q h
  constructor
  · exact actualOldNativeRatioEFromRawRowLocal432 Win A AAnew O y x B S hB hS hO hA hA' i j
  · exact actualOldNativeRatioLinearFromRawRowLocal432 Win A AAnew O y x B S hB hS hO hA hA' i
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRatioFormulaLocal432
