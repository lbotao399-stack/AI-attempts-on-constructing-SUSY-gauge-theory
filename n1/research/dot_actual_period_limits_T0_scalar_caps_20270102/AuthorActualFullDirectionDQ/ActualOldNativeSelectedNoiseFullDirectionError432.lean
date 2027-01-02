import ActualOldNativeSelectedNoiseOffFlatColumnError432
import Step05ActualNativeInsertedFactorUniformOrder432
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


/-- Real scalar right-trivialized selected raw DQ evaluated on an
arbitrary true fine insertion is exactly the finite sum of the
original physical one-hot DQ columns. No arbitrary linearized
predictor is introduced. Differentiability is the actual successful
raw local germ (from the old same Borel weak branch). -/
theorem actualOldNativeSelectedNoiseFullDirectionDQ432
    (w0:ActualFrameInput N.val)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2))
    (hBond:rawBondOK432 G U a e)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hDiff:DifferentiableAt ℝ (fun x:ActualFrameInput N.val=>fundamental
      (rawPredictor432 G (actualOldPhysicalInsertedField432 U x) a β hδQ e)) 0):
    let Q:=fun s:ℝ=>rawPredictor432 G (actualOldPhysicalInsertedField432 U (s•w0)) a β hδQ e
    let Q0:=rawPredictor432 G U a β hδQ e
    colorCoeff (deriv (fun s=>fundamental (Q s)) 0*star (fundamental Q0)) color=
      ∑p:ActualOldDirectCol432 N,w0 p*actualOldDirectReferenceDQValue432 N U ((D) e) color p:=by
  intro Q Q0
  let f:=fun x:ActualFrameInput N.val=>fundamental
    (rawPredictor432 G (actualOldPhysicalInsertedField432 U x) a β hδQ e)
  let L:=fderiv ℝ f 0
  let J:ActualFrameInput N.val→L[ℝ]ℝ:=(rawTopColorCoeffCLM432 color).comp
    ((rawTopNativeMat2RightMulCLM432 (star (fundamental Q0))).comp L)
  have hline(x:ActualFrameInput N.val):HasDerivAt (fun s:ℝ=>f (s•x)) (L x) 0:=by
    have hh:HasDerivAt (fun s:ℝ=>s•x) x 0:=by
      have hh := (hasDerivAt_id (𝕜:=ℝ) 0).smul_const x
      rwa [one_smul] at hh
    have hf:DifferentiableAt ℝ f ((0:ℝ)•x):=by rw [zero_smul];exact hDiff
    have hfd:=hf.hasFDerivAt.comp_hasDerivAt 0 hh
    rw [zero_smul] at hfd
    exact hfd
  have hb(p:ActualOldDirectCol432 N):J (actualOldDirectFrameInput432 N p)=
      actualOldDirectReferenceDQValue432 N U ((D) e) color p:=by
    have hp:=actualOldNativeSameBorelSelectedDQValue432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      U p a β hδQ e color hδ hsmall hL hR hBond hmember
    change colorCoeff (deriv (fun s:ℝ=>f (s•actualOldDirectFrameInput432 N p)) 0*
      star (fundamental Q0)) color=_ at hp
    rw [(hline (actualOldDirectFrameInput432 N p)).deriv] at hp
    exact hp
  have hw:w0=∑p:ActualOldDirectCol432 N,w0 p•actualOldDirectFrameInput432 N p:=by
    funext y
    simp [actualOldDirectFrameInput432,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change colorCoeff (deriv (fun s:ℝ=>f (s•w0)) 0*star (fundamental Q0)) color=_
  rw [(hline w0).deriv]
  change J w0=_
  calc
    J w0=J (∑p:ActualOldDirectCol432 N,w0 p•actualOldDirectFrameInput432 N p):=congrArg J hw
    _=_:=by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [map_smul,hb,smul_eq_mul]

/-- The true full-direction selected noise curvature derivative
differs from minus the original finite affine DQ by the same
off-flat matrix discrepancy price (not a sum over independent
predictor derivatives or another Q law). -/
theorem actualOldNativeSelectedNoiseFullDirectionOffFlatError432
    (Vg:SU2)(w0:ActualFrameInput N.val)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2))
    (hBond:rawBondOK432 G U a e)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hDiff:DifferentiableAt ℝ (fun x:ActualFrameInput N.val=>fundamental
      (rawPredictor432 G (actualOldPhysicalInsertedField432 U x) a β hδQ e)) 0):
    let Q:=fun s:ℝ=>rawPredictor432 G (actualOldPhysicalInsertedField432 U (s•w0)) a β hδQ e
    let Q0:=rawPredictor432 G U a β hδQ e
    let A:=deriv (fun s=>fundamental (Q s)) 0
    |deriv (fun s=>colorCoeff (fundamental (Vg*(Q s)⁻¹)) color) 0+
      ∑p:ActualOldDirectCol432 N,w0 p*actualOldDirectReferenceDQValue432 N U ((D) e) color p|≤
      ‖rawTopColorCoeffCLM432 color‖*‖fundamental (Vg*Q0⁻¹)-1‖*‖A*star (fundamental Q0)‖:=by
  intro Q Q0 A
  have hd:DifferentiableAt ℝ (fun s=>fundamental (Q s)) 0:=by
    let f:=fun x:ActualFrameInput N.val=>fundamental
      (rawPredictor432 G (actualOldPhysicalInsertedField432 U x) a β hδQ e)
    have hf:DifferentiableAt ℝ f ((0:ℝ)•w0):=by rw [zero_smul];exact hDiff
    have hline:DifferentiableAt ℝ (fun s:ℝ=>s•w0) 0:=by fun_prop
    have hc:=hf.comp 0 hline
    exact hc
  have h:=actualOldNativeOffFlatNoiseDerivativeError432 Vg Q 0 A hd.hasDerivAt color
  have hQ0:Q 0=Q0:=by unfold Q Q0; simp only [zero_smul,actualOldPhysicalInsertedFieldZero432]
  dsimp only at h
  rw [hQ0] at h
  have he:=actualOldNativeSelectedNoiseFullDirectionDQ432 (hNM:=hNM) T axialDecode member decode
    δF δQ Cn U a β hδQ e color w0 hδ hsmall hL hR hBond hmember hDiff
  change colorCoeff (A*star (fundamental Q0)) color=_ at he
  rw [he] at h
  exact h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedNoiseFullDirectionDQ432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedNoiseFullDirectionOffFlatError432
