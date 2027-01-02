import ActualOldNativeCanonicalRatioFormulaLocal432
import ActualOldNativeRatioFullLabelFormulaLocal432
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
local instance b1CanonicalLabelFormulaN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1CanonicalLabelFormulaM : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1CanonicalLabelFormulaNonempty : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cut:ℕ)





variable {Seed:Type}[Fintype Seed]
local instance b1CanonicalLabelFormulaMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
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

local instance b1CanonicalLabelFormulaActive:DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _
local notation "A"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen

variable (T':H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V':Config M.val)(UF':Config N.val)
local notation "AAnew"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T' V' axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag UF' dchart cfrozen χfrozen

local notation "Act" => ActualOldOrdinaryActiveCol432 N M step.L sites r tree
local notation "actLoc" => (Function.Embedding.mk Subtype.val Subtype.val_injective : Act↪Col)

/-- Same actual full selected ratio coefficient, including linear and all
complete repeated ordered quadratic labels. Every coefficient is a genuine
function of local selected row read neighborhoods at its literal vertices.
Fixed actual sites/tree/window guard; do not replace potential support
with its evaluated nonzero roster. -/
theorem actualOldNativeCanonicalFullRatioLabelFormulaLocal432(P:ℕ)
    (hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))(hLift':∀h i k,|(T' h).lift i k|≤(P:ℤ))(hr:0≤r)
    (β:ℂ)(g:ℝ)(q:RatioLabel Col Act):
    let B:=actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P
    let S:=r/10+2
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) step.L r
    let x:=actualOldNativePhysicalColumnAnchor432 N M step.L
    let y:=actualOldNativeAllChannelRowAnchor432 N M step.L
    (∀z∈ratioFullReads actLoc q,∀rr p,dist (x z) (y rr)≤3*B+2*S→
      dist (x z) (x p)≤2*B+2*S→(A).L rr p=(AAnew).L rr p)→
    (∀z∈ratioFullReads actLoc q,∀rr,dist (x z) (y rr)≤3*B+2*S→(A).f rr=(AAnew).f rr)→
    ratioCoefficient (fullSelectedGram Win A) O (fullSelectedSource Win A) β g actLoc q=
      ratioCoefficient (fullSelectedGram Win AAnew) O (fullSelectedSource Win AAnew) β g actLoc q:=by
  intro B S O x y hL hf
  have hB:0≤B:=by
    unfold B actualOldNativeCanonicalRowSupportRadius432
    apply le_trans _ (le_max_left _ _)
    positivity
  have hS:0≤S:=by unfold S;linarith
  have hO:∀i j:Col,j∈O.patch i→dist (x i) (x j)≤S:=
    fun i j hj=>actualOldNativeOwnWindowInterior432 N M step.L step.hL hNM r hr i j hj
  have hA:∀rr p,B<dist (y rr) (x p)→(A).L rr p=0:=
    fun rr p h=>actualOldNativeCanonicalRowOutsideRadius432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ
      steps row v cut sites r tag UF dchart cfrozen χfrozen P hLift rr p h
  have hA':∀rr p,B<dist (y rr) (x p)→(AAnew).L rr p=0:=
    fun rr p h=>actualOldNativeCanonicalRowOutsideRadius432 (hNM:=hNM) T' V' axialDecode member decode δF δQ Cn a b hδQ
      steps row v cut sites r tag UF' dchart cfrozen χfrozen P hLift' rr p h
  exact actualOldNativeRatioFullLabelFormulaLocal432 Win A AAnew O y x B S hB hS hO hA hA' β g actLoc q hL hf
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalFullRatioLabelFormulaLocal432
