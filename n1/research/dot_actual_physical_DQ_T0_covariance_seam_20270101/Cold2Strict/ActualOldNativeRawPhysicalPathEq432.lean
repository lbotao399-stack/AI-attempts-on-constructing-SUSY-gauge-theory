import ActualOldNativeChosenLogDerivative432
import ActualOldNativeChosenLogBasedMin432
import ActualOldPhysicalReferenceGermDerivativeRebind432
import ActualOldNativeRawBondOKAlongInsertionEndpoints432
import ActualOldNativeRawPhysicalMeanEndpoints432

/-! Actual historical raw predictor and direct physical DQ have
the same derivative on their genuine selected smooth success
branch. The actual inserted field, global chosen h/c compact
minima, uniform before-L threshold, original decoder table and
both successful masks are retained. No arbitrary DQ callback,
external H inverse, or continuity of minimizer selection. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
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
variable (ζ:ℝ→Site M.val→FrameVec I)
def actualOldNativeRawPhysicalPathBond432(t:ℝ)(e:Link M.val):ActualFirstProtectedBondRecord432 N (I:=I) step.L step.J:=
  {actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM e with
    zL:=ζ t e.1,zR:=ζ t (advance e.1 e.2)}
local notation "D" => actualOldNativeRawPhysicalPathBond432 (hNM:=hNM) T ζ

theorem actualOldNativeRawPhysicalPathEq432
    (a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)(e:Link M.val)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2))
    (hBond:rawBondOK432 G U a e)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hζL:ContinuousAt (fun t=>ζ t e.1) 0)(hζR:ContinuousAt (fun t=>ζ t (advance e.1 e.2)) 0)
    (hminL:∀ᶠ t in 𝓝 (0:ℝ),∀f:I→SU2,
      totalCost (actualOldOrderedCompactBasedPair432 ((Ut) t) ((Wt) e.1)) (fun _=>1/24)
        (fun i=>actualFrameExpGroup (fun k=>ζ t e.1 (i,k)))≤
      totalCost (actualOldOrderedCompactBasedPair432 ((Ut) t) ((Wt) e.1)) (fun _=>1/24) f)
    (hminR:∀ᶠ t in 𝓝 (0:ℝ),∀f:I→SU2,
      totalCost (actualOldOrderedCompactBasedPair432 ((Ut) t) ((Wt) (advance e.1 e.2))) (fun _=>1/24)
        (fun i=>actualFrameExpGroup (fun k=>ζ t (advance e.1 e.2) (i,k)))≤
      totalCost (actualOldOrderedCompactBasedPair432 ((Ut) t) ((Wt) (advance e.1 e.2))) (fun _=>1/24) f):
    ∀ᶠ t in 𝓝 (0:ℝ),fundamental (rawPredictor432 G ((Ut) t) a β hδQ e)=
      actualOldDirectReferencePredictorMatrix432 N ((Ut) t) ((D) t e):=by
  have hF:δF≤actualOldNativeUniformDeltaF432:=hsmall
  have hLe:=actualOldNativeRawSiteOKEventuallyInserted432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U b e.1 hL
  have hRe:=actualOldNativeRawSiteOKEventuallyInserted432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U b (advance e.1 e.2) hR
  have hBe:=actualOldNativeRawBondOKEventuallyInsertedEndpoints432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U b a e ζ hζL hζR hδ hF hminL hminR hmember hL hR hBond
  filter_upwards [hLe,hRe,hminL,hminR,hBe] with t hLt hRt hmLt hmRt hBt
  let Tt:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I):={T with z:=ζ t}
  exact actualOldNativeRawPhysicalNormalizedMeanEndpoints432 (hNM:=hNM) Tt axialDecode member decode δF δQ Cn a ((Ut) t)
    e hmLt hmRt hδ hF β hδQ hmember hLt hRt hBt
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawPhysicalPathEq432
