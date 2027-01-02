import ActualOldNativeAnnularSignedReadRestriction432
import ActualOldNativeSignedDQCoarseReadLocality432
import ActualOldNativeSameBorelSelectedDQReadLocal432
import ActualOldNativeSignedAffineCoordinateInverse432
import ActualOldProtectedDQCompleteReadZeroRebound432
import ActualOldNativeSignedCopiedInputCLM432
import ActualOldNativeAllChannelCopiedAffineRows432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
open Filter
set_option quotPrecheck false
set_option maxHeartbeats 2000000
noncomputable section
attribute [local instance] Classical.propDecidable
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "H"=>ActualOldNativeAffineChannel432
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" h => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn


variable (V W:Config M.val)(h:H)(e:Link M.val)(c:Fin 3)(q:ActualOldDirectCol432 N)
local notation "old"=>actualOldNativeAffineSignedStoredInv432 h q.1
local notation "Us" W=>actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L W) h
local notation "D" W=>actualOldNativeAffineChosenBond432 (hNM:=hNM) T W h e
local notation "R"=>actualFirstProtectedCompleteMidReads432 (D V).rootL (D V).rootR (D V).lift step.L step.J (D V).axis
variable (a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)

/-- Union of the complete successful physical predictor numerical
read roster and the actual original one-hot DQ potential, both
literal on the same chosen physical record. This union is a
structural read support, independent of evaluated column values. -/
def actualOldNativeAnnularNoiseReadSet432(V:Config M.val)(h:H)(e:Link M.val):Finset (Link N.val):=
  actualOldNativeRawGoodBondReads432 (G h) e ∪
      actualFirstProtectedCompleteMidReads432
        (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e).rootL
        (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e).rootR
        (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e).lift step.L step.J
        (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e).axis

theorem actualOldNativeAnnularNoiseAffineRestriction432
    (V:Config M.val)(h:H)(e:Link M.val)(c:Fin 3)(w:ActualFrameInput N.val):
    let E:=actualOldNativeAnnularPhysicalReadSet432 h
      (actualOldNativeAnnularNoiseReadSet432 (hNM:=hNM) T axialDecode member decode δF δQ Cn V h e)
    let L:=actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T V h e c
    (∑q:ActualOldDirectCol432 N,actualOldNativeMarkReadRestriction432 E w q*L q)=
      ∑q:ActualOldDirectCol432 N,w q*L q:=by
  intro E L
  apply actualOldNativeAnnularAffineDirectionRestriction432
  intro q hq
  apply actualOldNativeSignedDQPhysicalColumnOutside432 (hNM:=hNM) T V h e c q
  intro hm
  apply hq
  apply Finset.mem_image.mpr
  refine ⟨actualOldNativeAffineSignedStoredInv432 h q.1,?_,actualOldNativeAffineSignedStoredInvRight432 h q.1⟩
  exact Finset.mem_union_right _ hm
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularNoiseAffineRestriction432
