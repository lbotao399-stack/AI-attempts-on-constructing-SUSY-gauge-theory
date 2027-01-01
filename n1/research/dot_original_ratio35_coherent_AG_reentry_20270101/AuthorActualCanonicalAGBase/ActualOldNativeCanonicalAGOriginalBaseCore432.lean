import ActualOldNativeCanonicalAGOrderedRows432
import ActualOldNativeSelectedGramBindingUnified432
/-! Exact actual empty source and Gram receiver. Good-side AG differs
only in f, so even before any good branch value comparison its L and
literal original identity-completed Gram are the SAME. Physical f
base equality is the prior exact selected good-carry receipt, stated
explicitly for the source receiver. -/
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
local notation "D"=>actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "cd"=>row.cdfine
local notation "κ"=>step.κ


variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree
local notation "af"=>actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen v.t χfrozen



variable {Mark:Type}
variable (dir:Mark→ActualFrameInput M.val)

local notation "AG" W:arg =>actualOldNativeAllChannelGoodRows432 (hNM:=hNM) T W axialDecode member decode
  δF δQ Cn a b hδQ steps row v W cut sf
  (actualOldNativeAffineSelectNoise432 (hNM:=hNM) T W sites r tree)
  (actualOldNativeCanonicalFrozenVec432 step.L sites r tree W UF dchart cfrozen v.t χfrozen)
  (actualOldNativeAllChannelGoodCandidateRoster432 step cut)


local notation "F" l:arg W:arg =>actualOldNativeCanonicalAGMarkedRows432 (hNM:=hNM) T axialDecode member decode
  δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen dir l W
local notation "AA" W:arg =>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T W axialDecode member decode
  δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen

theorem actualOldNativeCanonicalAGEmptyL432(W:Config M.val)
    (q:ActualOldNativeAllChannelInputRow432 N M)(p:ActualOldDirectCol432 N):
    (F [] W).L q p=(AA W).L q p:=by
  rw [actualOldNativeCanonicalAGMarkedRowsEmpty432]
  rfl

theorem actualOldNativeCanonicalAGEmptyGram432(W:Config M.val):
    fullSelectedGram Win (F [] W)=fullSelectedGram Win (AA W):=by
  ext x y
  unfold fullSelectedGram
  congr 1

theorem actualOldNativeCanonicalAGEmptySource432(W:Config M.val)
    (hSamef:∀q:ActualOldNativeAllChannelInputRow432 N M,(AG W).f q=(AA W).f q):
    fullSelectedSource Win (F [] W)=fullSelectedSource Win (AA W):=by
  funext x
  unfold fullSelectedSource
  apply Finset.sum_congr rfl
  intro q _
  unfold Windows.coeff
  rw [actualOldNativeCanonicalAGEmptyL432,actualOldNativeCanonicalAGMarkedRowsEmpty432,hSamef]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalAGEmptyGram432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalAGEmptySource432
