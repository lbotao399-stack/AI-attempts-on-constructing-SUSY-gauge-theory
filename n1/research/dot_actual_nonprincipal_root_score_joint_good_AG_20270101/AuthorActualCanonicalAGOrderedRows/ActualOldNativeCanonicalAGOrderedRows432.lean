import ActualOldNativeAllChannelGoodCandidateRows432
import ActualOldNativeAllChannelCanonicalSelectedRows432
import ActualOldNativeOrderedPhysicalMarkDerivative432
/-! Literal actual good-side affine family, not an independent fitted F callback. -/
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

local notation "AG" W:arg=>actualOldNativeAllChannelGoodRows432 (hNM:=hNM) T W axialDecode member decode
  δF δQ Cn a b hδQ steps row v W cut sf
  (actualOldNativeAffineSelectNoise432 (hNM:=hNM) T W sites r tree)
  (actualOldNativeCanonicalFrozenVec432 step.L sites r tree W UF dchart cfrozen v.t χfrozen)
  (actualOldNativeAllChannelGoodCandidateRoster432 step cut)

/-- The actual ordered mixed affine family on one external V, with
    fixed tag/seed/forest and original good-side selected rows. -/
def actualOldNativeCanonicalAGMarkedRows432(as:List Mark)(W:Config M.val):
    Rows (ActualOldDirectCol432 N) (ActualOldNativeAllChannelInputRow432 N M) where
  L q p:=actualOldNativeOrderedPhysicalMarkedValue432
    (fun U:Config M.val=>(AG U).L q p) dir as W
  f q:=actualOldNativeOrderedPhysicalMarkedValue432
    (fun U:Config M.val=>(AG U).f q) dir as W

theorem actualOldNativeCanonicalAGMarkedRowsEmpty432(W:Config M.val):
    actualOldNativeCanonicalAGMarkedRows432 (hNM:=hNM) T axialDecode member decode
      δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen dir [] W=AG W:=by
  have hExt {GG RR:Type}(X Y:Rows GG RR)(hL:X.L=Y.L)(hf:X.f=Y.f):X=Y:=by
    cases X
    cases Y
    cases hL
    cases hf
    rfl
  apply hExt
  · funext q p
    simp [actualOldNativeCanonicalAGMarkedRows432,actualOldNativeOrderedPhysicalMarkedValue432,
      actualOldNativeOrderedPhysicalMarkFamily432,actualOldNativeOrderedInsertions432]
  · funext q
    simp [actualOldNativeCanonicalAGMarkedRows432,actualOldNativeOrderedPhysicalMarkedValue432,
      actualOldNativeOrderedPhysicalMarkFamily432,actualOldNativeOrderedInsertions432]

local notation "F" as:arg W:arg=>actualOldNativeCanonicalAGMarkedRows432 (hNM:=hNM) T axialDecode member decode
  δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen dir as W

theorem actualOldNativeCanonicalAGMarkedLCurve432(a0:Mark)(as:List Mark)(W:Config M.val)
    (q:ActualOldNativeAllChannelInputRow432 N M)(p:ActualOldDirectCol432 N)
    (h:ContDiffAt ℝ (as.length+1:ℕ∞ω)
      (actualOldNativeOrderedPhysicalMarkFamily432 (fun U:Config M.val=>(AG U).L q p) dir (a0::as) W) 0):
    HasDerivAt (fun s:ℝ=>(F as (actualOldPhysicalInsertedField432 W (s•dir a0))).L q p)
      ((F (a0::as) W).L q p) 0:=
  actualOldNativeOrderedPhysicalMarkDerivative432
    (fun U:Config M.val=>(AG U).L q p) dir a0 as W h

theorem actualOldNativeCanonicalAGMarkedfCurve432(a0:Mark)(as:List Mark)(W:Config M.val)
    (q:ActualOldNativeAllChannelInputRow432 N M)
    (h:ContDiffAt ℝ (as.length+1:ℕ∞ω)
      (actualOldNativeOrderedPhysicalMarkFamily432 (fun U:Config M.val=>(AG U).f q) dir (a0::as) W) 0):
    HasDerivAt (fun s:ℝ=>(F as (actualOldPhysicalInsertedField432 W (s•dir a0))).f q)
      ((F (a0::as) W).f q) 0:=
  actualOldNativeOrderedPhysicalMarkDerivative432
    (fun U:Config M.val=>(AG U).f q) dir a0 as W h

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalAGMarkedRowsEmpty432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalAGMarkedLCurve432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalAGMarkedfCurve432
