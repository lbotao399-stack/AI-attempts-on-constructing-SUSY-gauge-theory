import ActualOldNativeOffFlatNoiseDerivativeError432
import ActualOldNativeSameBorelPhysicalDQValue432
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
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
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

/-- Literal selected native raw predictor and its actual original
direct reference DQ, along the same true fine one-hot insertion.
Off-flat curvature derivative differs from minus DQ by the genuine
coarse discrepancy times true matrix derivative. When Vg is the
actual same signed coarse link this is the required local error;
the separate signed spatial predictor registration is not inferred. -/
theorem actualOldNativeSelectedNoiseOffFlatColumnError432
    (Vg:SU2)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2))
    (hBond:rawBondOK432 G U a e)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d):
    let Q:=fun s:ℝ=>rawPredictor432 G ((Ut) s) a β hδQ e
    let A:=deriv (fun s=>fundamental (Q s)) 0
    let Q0:=rawPredictor432 G U a β hδQ e
    |deriv (fun s=>colorCoeff (fundamental (Vg*(Q s)⁻¹)) color) 0+
       actualOldDirectReferenceDQValue432 N U ((D) e) color q|≤
      ‖rawTopColorCoeffCLM432 color‖*‖fundamental (Vg*Q0⁻¹)-1‖*
        ‖A*star (fundamental Q0)‖:=by
  intro Q A Q0
  have hSame:=actualOldNativeSameBorelSelectedDQReentry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U q a β hδQ e hδ hsmall hL hR hBond hmember
  have hA:HasDerivAt (fun s=>fundamental (Q s)) A 0:=by
    unfold A
    rw [hSame.2.deriv]
    exact hSame.2
  have hQ0:Q 0=Q0:=by unfold Q Q0; simp only [zero_smul,actualOldPhysicalInsertedFieldZero432]
  have h:=actualOldNativeOffFlatNoiseDerivativeError432 Vg Q 0 A hA color
  dsimp only at h
  rw [hQ0] at h
  have hdq:=actualOldNativeSameBorelSelectedDQValue432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U q a β hδQ e color hδ hsmall hL hR hBond hmember
  change colorCoeff (A*star (fundamental Q0)) color=_
    at hdq
  rw [hdq] at h
  exact h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedNoiseOffFlatColumnError432
