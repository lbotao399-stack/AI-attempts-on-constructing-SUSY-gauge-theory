import ActualOldNativeChosenLogDerivative432
import ActualOldNativeChosenLogBasedMin432
import ActualOldPhysicalReferenceGermDerivativeRebind432
import ActualOldNativeRawPhysicalPathEq432


/-! Actual historical raw predictor and direct physical DQ have
the same derivative on their genuine selected smooth success
branch. The actual inserted field, global chosen h/c compact
minima, uniform before-L threshold, original decoder table and
both successful masks are retained. No arbitrary DQ callback,
external H inverse, or continuity of minimizer selection. -/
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
set_option maxHeartbeats 500000
noncomputable section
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
def actualOldNativeChosenLogCurve432(h:ℝ→I→SU2)(c:ℝ→SU2)(t:ℝ):FrameVec I:=
  fun p=>actualOldCompactLogVector432 (c t*h t p.1) p.2

theorem actualOldNativeChosenLogMinEventually432(y:Site M.val)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hOK:rawSiteOK432 G U y)
    (h:ℝ→I→SU2)(c:ℝ→SU2)
    (hm:∀(t:ℝ)(f:I→SU2),
      totalCost (actualOldOrderedCompactBasedPair432 ((Ut) t) ((Wt) y)) (fun _=>1/24) (h t)≤
      totalCost (actualOldOrderedCompactBasedPair432 ((Ut) t) ((Wt) y)) (fun _=>1/24) f)
    (hc:∀(t:ℝ)(f:SU2),actualOldCompactMeanAngleCost432 (h t) (c t)≤
      actualOldCompactMeanAngleCost432 (h t) f):
    ∀ᶠ t in 𝓝 (0:ℝ),∀f:I→SU2,
      totalCost (actualOldOrderedCompactBasedPair432 ((Ut) t) ((Wt) y)) (fun _=>1/24)
        (fun i=>actualFrameExpGroup (fun k=>actualOldNativeChosenLogCurve432 h c t (i,k)))≤
      totalCost (actualOldOrderedCompactBasedPair432 ((Ut) t) ((Wt) y)) (fun _=>1/24) f:=by
  have he:=actualOldNativeRawSiteOKEventuallyInserted432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U b y hOK
  filter_upwards [he] with t ht
  exact actualOldNativeChosenLogBasedMin432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    ((Ut) t) y hδ hsmall ht (h t) (c t) (hm t) (hc t)

variable (h:ℝ→Site M.val→I→SU2)(c:ℝ→Site M.val→SU2)
def actualOldNativeChosenLogFamily432(t:ℝ)(y:Site M.val):FrameVec I:=
  actualOldNativeChosenLogCurve432 (fun s=>h s y) (fun s=>c s y) t
local notation "Z" => actualOldNativeChosenLogFamily432 h c
local notation "D" => actualOldNativeRawPhysicalPathBond432 (hNM:=hNM) T Z

theorem actualOldNativeFundamentalNonzero432(u:SU2):fundamental u≠0:=by
  intro he
  have hh:=fund_mul u u⁻¹
  rw [mul_inv_cancel,fund_one,he,zero_mul] at hh
  exact (one_ne_zero : (1:Mat2)≠0) hh

theorem actualOldNativeRawDQSameLawEndpoints432
    (a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)(e:Link M.val)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2))
    (hBond:rawBondOK432 G U a e)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hm:∀(t:ℝ)(y:Site M.val),y=e.1∨y=advance e.1 e.2→∀(f:I→SU2),
      totalCost (actualOldOrderedCompactBasedPair432 ((Ut) t) ((Wt) y)) (fun _=>1/24) (h t y)≤
      totalCost (actualOldOrderedCompactBasedPair432 ((Ut) t) ((Wt) y)) (fun _=>1/24) f)
    (hc:∀(t:ℝ)(y:Site M.val),y=e.1∨y=advance e.1 e.2→∀(f:SU2),
      actualOldCompactMeanAngleCost432 (h t y) (c t y)≤actualOldCompactMeanAngleCost432 (h t y) f):
    fundamental (rawPredictor432 G U a β hδQ e)=actualOldDirectReferencePredictorMatrix432 N U ((D) 0 e) ∧
    HasDerivAt (fun t=>fundamental (rawPredictor432 G ((Ut) t) a β hδQ e))
      (deriv (actualOldDirectReferencePredictorGerm432 N U ((D) 0 e) q) 0) 0:=by
  have hE0:(Ut) 0=U:=by simp [actualOldPhysicalInsertedFieldZero432]
  have hminL:=actualOldNativeChosenLogMinEventually432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U q e.1
    hδ hsmall hL (fun t=>h t e.1) (fun t=>c t e.1)
    (fun t=>hm t e.1 (.inl rfl)) (fun t=>hc t e.1 (.inl rfl))
  have hminR:=actualOldNativeChosenLogMinEventually432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U q (advance e.1 e.2)
    hδ hsmall hR (fun t=>h t (advance e.1 e.2)) (fun t=>c t (advance e.1 e.2))
    (fun t=>hm t (advance e.1 e.2) (.inr rfl)) (fun t=>hc t (advance e.1 e.2) (.inr rfl))
  have hZL:=actualOldNativeChosenLogDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U b e.1
    hδ hsmall hL (fun t=>h t e.1) (fun t=>c t e.1)
    (fun t=>hm t e.1 (.inl rfl)) (fun t=>hc t e.1 (.inl rfl))
  have hZR:=actualOldNativeChosenLogDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U b (advance e.1 e.2)
    hδ hsmall hR (fun t=>h t (advance e.1 e.2)) (fun t=>c t (advance e.1 e.2))
    (fun t=>hm t (advance e.1 e.2) (.inr rfl)) (fun t=>hc t (advance e.1 e.2) (.inr rfl))
  have hSame:=actualOldNativeRawPhysicalPathEq432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U q Z
    a β hδQ e hδ hsmall hL hR hBond hmember hZL.continuousAt hZR.continuousAt hminL hminR
  have hSame0:=hSame.self_of_nhds
  rw [hE0] at hSame0
  have hn:actualOldDirectReferencePredictorMatrix432 N U ((D) 0 e)≠0:=by
    rw [←hSame0]
    exact actualOldNativeFundamentalNonzero432 _
  have hP:=actualOldPhysicalReferenceGermDerivativeRebind432 N U ((D) 0 e) q
    (fun t=>(Z) t e.1) (fun t=>(Z) t (advance e.1 e.2)) rfl rfl hZL hZR hn
  exact ⟨hSame0,hasDerivAt_iff_hasFDerivAt.mpr ((hasDerivAt_iff_hasFDerivAt.mp hP).congr_of_eventuallyEq hSame)⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawDQSameLawEndpoints432
