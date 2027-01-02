import ActualOldNativeRawDQSameLawEndpoints432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
open Filter
set_option maxHeartbeats 300000
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (U:Config N.val)(q:ActualOldDirectCol432 N)
local notation "b" => actualOldDirectFrameInput432 N q
local notation "Ut" => fun t:ℝ=>actualOldPhysicalInsertedField432 U (t • b)
local notation "Wt" => fun y:Site M.val=>actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)
theorem actualOldNativeRawSelectedDerivativeExists432
    (a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)(e:Link M.val)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2))
    (hBond:rawBondOK432 G U a e)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d):
    ∃d:Mat2,HasDerivAt (fun t=>fundamental (rawPredictor432 G ((Ut) t) a β hδQ e)) d 0:=by
  have hex:∀(t:ℝ)(y:Site M.val),∃h:I→SU2,∀f:I→SU2,
      totalCost (actualOldOrderedCompactBasedPair432 ((Ut) t) ((Wt) y)) (fun _=>1/24) h≤
      totalCost (actualOldOrderedCompactBasedPair432 ((Ut) t) ((Wt) y)) (fun _=>1/24) f:=
    fun t y=>actualOldCompactFrameMinExists432 _ _
  let h:=fun t y=>Classical.choose (hex t y)
  let c:=fun t y=>Classical.choose (actualOldCompactMeanAngleMinExists432 (h t y))
  have hm:∀(t:ℝ)(y:Site M.val),y=e.1∨y=advance e.1 e.2→∀(f:I→SU2),
      totalCost (actualOldOrderedCompactBasedPair432 ((Ut) t) ((Wt) y)) (fun _=>1/24) (h t y)≤
      totalCost (actualOldOrderedCompactBasedPair432 ((Ut) t) ((Wt) y)) (fun _=>1/24) f:=
    fun t y _=>Classical.choose_spec (hex t y)
  have hc:∀(t:ℝ)(y:Site M.val),y=e.1∨y=advance e.1 e.2→∀(f:SU2),
      actualOldCompactMeanAngleCost432 (h t y) (c t y)≤actualOldCompactMeanAngleCost432 (h t y) f:=
    fun t y _=>Classical.choose_spec (actualOldCompactMeanAngleMinExists432 (h t y))
  have hd:=actualOldNativeRawDQSameLawEndpoints432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U q h c
    a β hδQ e hδ hsmall hL hR hBond hmember hm hc
  exact ⟨_,hd.2⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSelectedDerivativeExists432
