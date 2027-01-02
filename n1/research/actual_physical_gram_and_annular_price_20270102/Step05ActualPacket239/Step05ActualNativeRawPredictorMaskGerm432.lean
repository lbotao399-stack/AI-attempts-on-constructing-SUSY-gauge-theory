import Step05ActualNativeRawPredictorFlatSmooth432
import ActualOldNativeJointSameBorelFlatIFTGiven432
import ActualOldNativeRawPhysicalUniformMean432
import Step05ActualOriginalNormalizedMeanGeneric432
import ActualOldNativeChosenLogBasedMin432
import ActualOldNativeRawSelectedFrameFromBasedLogs432
import Step05ActualOriginalProtectedRootSmoothCore432


/-! Actual chosen compact log branch on complete inserted
physical input, not a freely supplied continuous log selection.
Uniform rawSiteOK persists, the actual h/c logs remain in a
single uniform weak chart and satisfy Y=0. The smooth IFT branch
must equal them locally by the same chart's injectivity. The
multivariate smoothness is on the original stored-link input. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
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

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

theorem rawTopNativeRawBondOKEventuallyFlat432(a:Site M.val→TagA)(e:Link M.val)(b:Link M.val→TagB)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(hδQ:(G).δQ≤1)
    (i j:Fin 2):
    ∀ᶠ t in 𝓝 (0:A),rawBondOK432 G (V t) a e:=by
  let Q:=rawTopNativeMatrixMean432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e
  have hQ:∀i j,ContDiffAt ℝ ⊤ (fun t:A=>Q t i j) 0:=by
    intro i j
    dsimp [Q,rawTopNativeMatrixMean432]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply ContDiffAt.sum
    intro b _
    change ContDiffAt ℝ ⊤ ((fun (_:A)=>rawBondWeight432 G e b) • (fun t:A=>fundamental (rawConnector432 G (V t) a e b) i j)) 0
    exact (contDiffAt_const (c:=rawBondWeight432 G e b) (x:=(0:A))).smul
      (actualOldNativeRawConnectorFlatSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e b hδ hsmall i j)
  have hQ0:Q 0=1:=by
    dsimp [Q,rawTopNativeMatrixMean432]
    rw [actualOldPhysicalInsertedFieldZero432]
    simp only [actualOldNativeRawConnectorFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e _ hδ hsmall,
      fund_one,←Finset.sum_smul]
    rw [rawBondWeightUnit432 G e,one_smul]
  have hn:Q 0≠0:=by rw [hQ0];exact one_ne_zero
  let ρ:=fun t:A=>(Matrix.trace (star (Q t)*Q t)).re/2
  have hρ:ContinuousAt ρ 0:=by
    have he:ρ=(fun t:A=>(∑u:Fin 2,∑v:Fin 2,((Q t v u).re^2+(Q t v u).im^2))/2):=by
      funext t
      simp [ρ,Matrix.trace,Matrix.mul_apply,Matrix.star_apply,Complex.mul_re,pow_two]
    rw [he]
    apply (ContDiffAt.continuousAt (n:=⊤) (𝕜:=ℝ))
    apply ContDiffAt.div_const
    apply ContDiffAt.sum
    intro u _
    apply ContDiffAt.sum
    intro v _
    exact ((Complex.reCLM.contDiff.contDiffAt.comp _ (hQ v u)).pow 2).add
      ((Complex.imCLM.contDiff.contDiffAt.comp _ (hQ v u)).pow 2)
  have hρ0:ρ 0=1:=by simp [ρ,hQ0,Matrix.trace,Fin.sum_univ_two]
  have hnorm:∀t:A,Real.sqrt (ρ t)=‖rawBondAverage432 G (V t) a e‖:=by
    intro t
    unfold ρ Q
    rw [rawTopNativeMatrixMeanLiteral432,actualOldNativeRawQuaternionRadius432,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hcost:ContinuousAt (fun t:A=>1-Real.sqrt (ρ t)) 0:=
    continuousAt_const.sub (Real.continuous_sqrt.continuousAt.comp hρ)
  have hOK:∀ᶠ t in 𝓝 (0:A),rawBondOK432 G (V t) a e:=by
    have he:∀ᶠ t in 𝓝 (0:A),1-Real.sqrt (ρ t)<δQ:=
      hcost.eventually_lt continuousAt_const (by simpa [hρ0] using hQpos)
    filter_upwards [he] with t ht
    change 1-‖rawBondAverage432 G (V t) a e‖<δQ
    rwa [hnorm] at ht
  exact hOK

theorem rawTopNativeRawPredictorMaskGerm432(a a':Site M.val→TagA)(b b':Link M.val→TagB)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(hδQ:(G).δQ≤1):
    (fun t:A=>rawPredictor432 G (V t) a b hδQ)=ᶠ[𝓝 0]
      (fun t:A=>rawPredictor432 G (V t) a' b' hδQ):=by
  have hSite:∀ᶠ t in 𝓝 (0:A),∀y:Site M.val,rawSiteOK432 G (V t) y:=by
    apply eventually_all.2
    intro y
    have h:=actualOldNativeRawSiteOKEventuallyFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ
    have hV:Tendsto V (𝓝 (0:A)) (𝓝 (fun _=>1)):=by
      have hh:ContinuousAt V (0:A):=(actualOldPhysicalInsertedFieldContinuous432 U0).continuousAt
      have h0:V (0:A)=(fun _=>1):=actualOldPhysicalInsertedFieldZero432 U0
      simpa only [h0] using hh.tendsto
    exact hV.eventually h
  have hBond:∀ᶠ t in 𝓝 (0:A),∀e:Link M.val,rawBondOK432 G (V t) a e:=by
    apply eventually_all.2
    intro e
    exact rawTopNativeRawBondOKEventuallyFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e b hδ hsmall hQpos hδQ 0 0
  filter_upwards [hSite,hBond] with t hs hb
  funext e
  have hConn(d:TagB):rawConnector432 G (V t) a e d=rawConnector432 G (V t) a' e d:=by
    unfold rawConnector432 rawSelectedFrame432
    simp only [if_pos (hs e.1),if_pos (hs (advance e.1 e.2))]
  have hMean:rawBondAverage432 G (V t) a e=rawBondAverage432 G (V t) a' e:=by
    unfold rawBondAverage432 actualAvg
    exact Finset.sum_congr rfl (fun d _=>by rw [hConn d])
  have hOK':rawBondOK432 G (V t) a' e:=by
    have h:=hb e
    unfold rawBondOK432 at h ⊢
    rw [←hMean]
    exact h
  unfold rawPredictor432 rawSelectedBond432
  simp only [dif_pos (hb e),dif_pos hOK']
  congr 1 <;> exact hMean

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRawBondOKEventuallyFlat432
#print axioms Step17Source.Occupied.Marked.rawTopNativeRawPredictorMaskGerm432
