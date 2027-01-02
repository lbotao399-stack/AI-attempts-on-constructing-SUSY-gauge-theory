import ActualOldNativeSelectedNoiseFullDirectionError432
import ActualOldNativeSignedFullDirectionalDQ432
import ActualOldNativeSignedCopiedInputNorm432
import ActualOldNativeAllChannelCopiedAffineRows432
import ActualOldNativeAnnularTaylorFromActualC2Jet432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualReplicaPlaquette851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
open Filter Set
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
local notation "H"=>ActualOldNativeAffineChannel432
variable (Ts:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)(h:H)(a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "U0"=>centeredReplica (n:=N.val) step.L V
local notation "Us"=>actualOldNativeAffineSignedField432 U0 h
local notation "Gs"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (Ts h) axialDecode member decode δF δQ Cn

/-- Actual selected signed predictor Taylor error on the same original
off-flat local direction. The signed physical column is the exact
transpose of the original signed insertion differential. First jet
and C² interval estimates of this SAME literal predictor give the
two quadratic errors; no extra derivative of the off-flat factor. -/
theorem actualOldNativeAnnularSignedNoiseTaylor432
    (e:Link M.val)(c:Fin 3)(w:ActualFrameInput N.val)(Vg:SU2)
    (C1 C2 C0 t:ℝ)(ht:0≤t)(hC1:0≤C1)(hC2:0≤C2)(hC0:0≤C0)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hL:rawSiteOK432 Gs Us e.1)(hR:rawSiteOK432 Gs Us (advance e.1 e.2))
    (hBond:rawBondOK432 Gs Us a e)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(Ts h).member d)
    (hDiff:DifferentiableAt ℝ (fun x:ActualFrameInput N.val=>fundamental
      (rawPredictor432 Gs (actualOldPhysicalInsertedField432 Us x) a β hδQ e)) 0)
    (hFirst:‖fderiv ℝ (fun x:ActualFrameInput N.val=>fundamental
      (rawPredictor432 Gs (actualOldPhysicalInsertedField432 Us x) a β hδQ e)) 0‖≤C1)
    (hBase:‖fundamental (Vg*(rawPredictor432 Gs Us a β hδQ e)⁻¹)-1‖≤C0*t)
    (hArc:∀s∈Icc (0:ℝ) 1,
      let f:=fun u:ℝ=>colorCoeff (fundamental (Vg*(rawPredictor432 Gs
        (actualOldPhysicalInsertedField432 Us (u•actualOldNativeSignedFrameInput432 U0 h w))
          a β hδQ e)⁻¹)) c
      ContDiffAt ℝ 2 f s∧|iteratedDeriv 2 f s|≤C2*‖actualOldNativeSignedFrameInput432 U0 h w‖^2):
    let Q0:=rawPredictor432 Gs Us a β hδQ e
    let Q1:=rawPredictor432 Gs (actualOldNativeAffineSignedField432
      (actualOldPhysicalInsertedField432 U0 w) h) a β hδQ e
    |colorCoeff (fundamental (Vg*Q1⁻¹)) c-colorCoeff (fundamental (Vg*Q0⁻¹)) c+
      ∑q:ActualOldDirectCol432 N,w q*actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) Ts V h e c q|≤
      C2*(2*‖w‖)^2+‖rawTopColorCoeffCLM432 c‖*(C0*t)*(C1*(2*‖w‖)):=by
  intro Q0 Q1
  let wH:=actualOldNativeSignedFrameInput432 U0 h w
  let Q:=fun s:ℝ=>rawPredictor432 Gs (actualOldPhysicalInsertedField432 Us (s•wH)) a β hδQ e
  let f:=fun s:ℝ=>colorCoeff (fundamental (Vg*(Q s)⁻¹)) c
  let A0:=fun x:ActualFrameInput N.val=>fundamental
      (rawPredictor432 Gs (actualOldPhysicalInsertedField432 Us x) a β hδQ e)
  have hline:HasDerivAt (fun s=>fundamental (Q s)) (fderiv ℝ A0 0 wH) 0:=by
    have hh:HasDerivAt (fun s:ℝ=>s•wH) wH 0:=by
      have hh:=(hasDerivAt_id (𝕜:=ℝ) 0).smul_const wH
      rwa [one_smul] at hh
    have hd:HasFDerivAt A0 (fderiv ℝ A0 0) ((0:ℝ)•wH):=by
      rw [zero_smul];exact hDiff.hasFDerivAt
    exact hd.comp_hasDerivAt 0 hh
  have hnorm:‖deriv (fun s=>fundamental (Q s)) 0*star (fundamental Q0)‖≤C1*‖wH‖:=by
    rw [hline.deriv]
    calc
      _≤‖fderiv ℝ A0 0 wH‖*‖star (fundamental Q0)‖:=norm_mul_le _ _
      _=‖fderiv ℝ A0 0 wH‖:=by rw [norm_star, fund_norm_one,mul_one]
      _≤_:=((fderiv ℝ A0 0).le_opNorm wH).trans (mul_le_mul_of_nonneg_right hFirst (norm_nonneg _))
  have hD:=actualOldNativeSelectedNoiseFullDirectionOffFlatError432 (hNM:=hNM) (Ts h)
    axialDecode member decode δF δQ Cn Us a β hδQ e c Vg wH hδ hsmall hL hR hBond hmember hDiff
  change |deriv f 0+∑p:ActualOldDirectCol432 N,wH p*actualOldDirectReferenceDQValue432 N Us
      (actualOldNativeAffineChosenBond432 (hNM:=hNM) Ts V h e) c p|≤_ at hD
  rw [actualOldNativeSignedDirectionalColumnSum432 U0 h w] at hD
  have hErr:|deriv f 0+∑q:ActualOldDirectCol432 N,w q*
      actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) Ts V h e c q|≤
      ‖rawTopColorCoeffCLM432 c‖*(C0*t)*(C1*‖wH‖):=
    hD.trans (mul_le_mul (mul_le_mul_of_nonneg_left hBase (norm_nonneg (rawTopColorCoeffCLM432 c))) hnorm
      (norm_nonneg _) (by positivity))
  have hT:=actualOldNativeScalarTaylorFromC2Jet432 f (C2*‖wH‖^2) (by positivity) hArc
  have hsum:|f 1-f 0+∑q:ActualOldDirectCol432 N,w q*
      actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) Ts V h e c q|≤
      C2*‖wH‖^2+‖rawTopColorCoeffCLM432 c‖*(C0*t)*(C1*‖wH‖):=by
    rw [show f 1-f 0+(∑q:ActualOldDirectCol432 N,w q*actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) Ts V h e c q)=(f 1-f 0-deriv f 0)+(deriv f 0+(∑q:ActualOldDirectCol432 N,w q*actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) Ts V h e c q)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hT hErr)
  have hq0:Q 0=Q0:=by simp [Q,Q0,actualOldPhysicalInsertedFieldZero432]
  have hq1:Q 1=Q1:=by
    simp only [Q,Q1,one_smul,actualOldNativeSignedInputInsertion432,wH]
  unfold f at hsum
  rw [hq0,hq1] at hsum
  refine hsum.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2
        (actualOldNativeSignedFrameInputNorm432 U0 h w)) hC2
  · exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (actualOldNativeSignedFrameInputNorm432 U0 h w) hC1) (by positivity)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularSignedNoiseTaylor432
