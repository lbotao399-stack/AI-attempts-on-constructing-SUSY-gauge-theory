import Step05ActualNativeActualConnectorUniformPrice432
import Step05ActualNativeActualPredictorUniformPrice432
import Step05ActualNativeRawPredictorFlatValue432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
open Filter
set_option maxHeartbeats 600000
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
variable (U:Config N.val)(y:Site M.val)
local notation "r" => fineCenter step.L step.hL hNM y
local notation "σ" => T.order y
local notation "Wt" => actualOrderedFrameTable r T.lift σ
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

def rawTopNativeActualPredictorPriceConst432(ψ:ActualOldBasedMatrixBank432 I→FrameVec I)
    (h0:ψ actualOldBasedFlatBank432=0)(hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432):ℝ:=
  (24*(1+rawTopNativeActualNormalizedMeanConst432))*rawTopNativeActualConnectorPriceConst432 ψ h0 hψ

theorem rawTopNativeActualPredictorFromRootedPrice432(ψ:ActualOldBasedMatrixBank432 I→FrameVec I)
    (h0:ψ actualOldBasedFlatBank432=0)(hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)
    (hUniq:∀ᶠ p in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:FrameVec I)),
        actualOldBasedFrameY432 p.1 p.2=0↔ψ p.1=p.2)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(hδQ:(G).δQ≤1)
    (P:ℕ)(hLift:∀i j,|T.lift i j|≤(P:ℤ))(a:Site M.val→TagA)(e:Link M.val)(b:Link M.val→TagB):
    let U0:Config N.val:=fun _=>1
    let V:=actualOldPhysicalInsertedField432 U0
    let f:=fun t:A=>fundamental (rawPredictor432 G (V t) a b hδQ e)
    1≤rawTopNativeActualPredictorPriceConst432 ψ h0 hψ∧f 0=1∧ContDiffAt ℝ ⊤ f 0∧
    ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ‖iteratedFDeriv ℝ k f 0‖≤
      (rawTopNativeActualPredictorPriceConst432 ψ h0 hψ*(1+P+step.L:ℝ))^k:=by
  intro U0 V f
  let C:=rawTopNativeActualNormalizedMeanConst432
  let B:=rawTopNativeActualConnectorPriceConst432 ψ h0 hψ
  let D:=B*(1+P+step.L:ℝ)
  have hC:0≤C:=rawTopNativeActualNormalizedMeanConstNonneg432
  have hConn(d:TagB):=rawTopNativeActualConnectorUniformPrice432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψ h0 hψ hUniq hδ hsmall P hLift a e d
  have hB:1≤B:=(hConn (b e)).1
  have hD:1≤D:=by unfold D;nlinarith
  have h:=rawTopNativeActualPredictorUniformPrice432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e b
    hδ hsmall hQpos hδQ D hD (fun d=>(hConn d).2.1) (fun d=>(hConn d).2.2)
  have hflat:f 0=1:=by
    unfold f V
    rw [actualOldPhysicalInsertedFieldZero432,actualOldNativeRawPredictorFlatValue432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e b hδ hsmall hQpos hδQ]
    exact fund_one
  refine ⟨by unfold rawTopNativeActualPredictorPriceConst432;nlinarith,hflat,h.1,?_⟩
  intro k hk hk4
  have hkF:(k.factorial:ℝ)≤24:=by exact_mod_cast Nat.factorial_le hk4
  have hA:1≤24*(1+C):=by linarith
  have hA':(k.factorial:ℝ)*C≤(24*(1+C))^k:=
    (mul_le_mul_of_nonneg_right hkF hC).trans ((by linarith : 24*C≤24*(1+C)).trans (by simpa using pow_le_pow_right₀ hA hk))
  calc
    _≤k.factorial*C*D^k:=h.2 k hk hk4
    _≤(24*(1+C))^k*D^k:=mul_le_mul_of_nonneg_right hA' (by positivity)
    _=(rawTopNativeActualPredictorPriceConst432 ψ h0 hψ*(1+P+step.L:ℝ))^k:=by
      rw [←mul_pow]
      unfold D B C rawTopNativeActualPredictorPriceConst432
      ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualPredictorFromRootedPrice432
