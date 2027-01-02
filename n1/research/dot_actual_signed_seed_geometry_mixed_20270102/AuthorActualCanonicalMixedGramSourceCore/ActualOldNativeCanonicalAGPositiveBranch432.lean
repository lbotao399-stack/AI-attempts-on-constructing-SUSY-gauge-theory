import ActualOldNativeCanonicalAGOrderedRows432
import ActualOldNativePositiveGramProtectedDomain432
/-! Exact actual AG and fixed Win positive branch. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFrameCompletedProjector851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix Matrix.Norms.L2Operator ContDiff
open XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
open XuGap.ActualRepairCompatiblePair851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cut:ℕ)





variable {Seed:Type}[Fintype Seed]
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:Site M.val→FrameOrder)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "cd"=>row.cdfine
local notation "κ"=>step.κ


variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree
local notation "af"=>actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen v.t χfrozen



variable {Mark:Type}
variable (dir:Mark→ActualFrameInput M.val)
open scoped Topology
open Filter XuGap.ActualFullGramEnergy851 XuGap.ActualSelectedGramWindowBinding851

local notation "AG" W:arg =>actualOldNativeAllChannelGoodRows432 (hNM:=hNM) T W axialDecode member decode
  δF δQ Cn a b hδQ steps row v W cut sf
  (actualOldNativeAffineSelectNoise432 (hNM:=hNM) T W sites r tree)
  (actualOldNativeCanonicalFrozenVec432 step.L sites r tree W UF dchart cfrozen v.t χfrozen)
  (actualOldNativeAllChannelGoodCandidateRoster432 step cut)


local notation "F" as:arg W:arg =>actualOldNativeCanonicalAGMarkedRows432 (hNM:=hNM) T axialDecode member decode
  δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen dir as W

variable (D:Set (Config M.val))
local notation "S0"=>actualPositiveGramBranch432 Win (fun W:Config M.val=>AG W) D

theorem actualOldNativeCanonicalAGPositiveBranch432
    (hstay:∀a0 W,W∈D→∀ᶠ s:ℝ in 𝓝 0,actualOldPhysicalInsertedField432 W (s•dir a0)∈D)
    (hL:∀W∈D,∀as:List Mark,∀q:ActualOldNativeAllChannelInputRow432 N M,∀p:ActualOldDirectCol432 N,
      ContDiffAt ℝ as.length
        (actualOldNativeOrderedPhysicalMarkFamily432 (fun U:Config M.val=>(AG U).L q p) dir as W) 0):
    (∀a0 W,actualOldPhysicalInsertedField432 W ((0:ℝ)•dir a0)=W)∧
    (∀a0 W,W∈S0→∀ᶠ s:ℝ in 𝓝 0,actualOldPhysicalInsertedField432 W (s•dir a0)∈S0)∧
    (∀W∈S0,(fullSelectedGram Win (F [] W)).PosDef)∧
    (∀a0 as W,W∈S0→∀q p,HasDerivAt
      (fun s:ℝ=>(F as (actualOldPhysicalInsertedField432 W (s•dir a0))).L q p)
      ((F (a0::as) W).L q p) 0):=by
  have hzero(a0:Mark)(W:Config M.val):actualOldPhysicalInsertedField432 W ((0:ℝ)•dir a0)=W:=by
    rw [zero_smul,actualOldPhysicalInsertedFieldZero432]
  have hc(a0:Mark)(W:Config M.val)(hW:W∈D)(q:ActualOldNativeAllChannelInputRow432 N M)(p:ActualOldDirectCol432 N):
      ContinuousAt (fun s:ℝ=>(AG (actualOldPhysicalInsertedField432 W (s•dir a0))).L q p) 0:=by
    have h:=actualOldNativeCanonicalAGMarkedLCurve432 (hNM:=hNM) T axialDecode member decode
      δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen dir a0 [] W q p
      (hL W hW [a0] q p)
    have he:∀U:Config M.val,F [] U=AG U:=fun U=>
      actualOldNativeCanonicalAGMarkedRowsEmpty432 (hNM:=hNM) T axialDecode member decode
        δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen dir U
    simpa only [he] using h.continuousAt
  refine ⟨hzero,?_,?_,?_⟩
  · intro a0 W hW
    exact actualPositiveGramBranchStay432 Win (fun W:Config M.val=>AG W) D
      (fun a W t=>actualOldPhysicalInsertedField432 W (t•dir a)) hzero hstay hc a0 W hW
  · intro W hW
    rw [actualOldNativeCanonicalAGMarkedRowsEmpty432]
    exact hW.2
  · intro a0 as W hW q p
    exact actualOldNativeCanonicalAGMarkedLCurve432 (hNM:=hNM) T axialDecode member decode
      δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen dir a0 as W q p
      (hL W hW.1 (a0::as) q p)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalAGPositiveBranch432
