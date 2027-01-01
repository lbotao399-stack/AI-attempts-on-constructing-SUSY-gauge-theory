import ActualOldNativeSameBorelSelectedDQReentry432
import ActualOldNativeRawSelectedDQBorel432
import ActualOldPhysicalBorelFrameBank432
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
set_option maxHeartbeats 2000000
noncomputable section
attribute [local instance] Classical.propDecidable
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

local notation "Tsel" => actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T U
local notation "D" => fun e=>actualFirstSharedSiteBondRecord432 N M step.L step.J (Tsel) step.hL hNM e
variable (a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)(e:Link M.val)(color:Fin 3)
theorem actualOldNativeSameBorelSelectedDQValue432
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2))
    (hBond:rawBondOK432 G U a e)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d):
    colorCoeff (deriv (fun t=>fundamental (rawPredictor432 G ((Ut) t) a β hδQ e)) 0*
      star (fundamental (rawPredictor432 G U a β hδQ e))) color=
      actualOldDirectReferenceDQValue432 N U ((D) e) color q:=by
  have hSame:=actualOldNativeSameBorelSelectedDQReentry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U q a β hδQ e hδ hsmall hL hR hBond hmember
  have he:deriv (fun t=>fundamental (rawPredictor432 G ((Ut) t) a β hδQ e)) 0=
      deriv (actualOldDirectReferencePredictorGerm432 N U ((D) e) q) 0:=by
    unfold deriv
    rw [(hasDerivAt_iff_hasFDerivAt.mp hSame.2).fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply,one_smul]
    rfl
  rw [he,hSame.1]
  rfl
theorem actualOldNativeSameBorelSelectedPhysicalDQBorel432
    (β:Link M.val→TagB)(hδQ:δQ≤1)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d):
    Measurable (fun U0:Config N.val=>if rawSiteOK432 G U0 e.1∧rawSiteOK432 G U0 (advance e.1 e.2)∧rawBondOK432 G U0 a e
      then actualOldDirectReferenceDQValue432 N U0
        (actualFirstSharedSiteBondRecord432 N M step.L step.J
          (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T U0) step.hL hNM e) color q
      else 0):=by
  classical
  have hM:=actualOldNativeRawSelectedDQBorel432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    q a β hδQ e color hδ hsmall hmember
  convert hM using 1
  funext U0
  by_cases hk:rawSiteOK432 G U0 e.1∧rawSiteOK432 G U0 (advance e.1 e.2)∧rawBondOK432 G U0 a e
  · simp only [if_pos hk]
    exact (actualOldNativeSameBorelSelectedDQValue432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      U0 q a β hδQ e color hδ hsmall hk.1 hk.2.1 hk.2.2 hmember).symm
  · simp [hk]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameBorelSelectedDQValue432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameBorelSelectedPhysicalDQBorel432
