import ActualProtectedRawConnectorSmoothJan02
import Step05ActualNativeRawPredictorFlatSmooth432

/-! Source candidate only. On the actual successful protected bond the literal
weighted mean is nonzero and remains in the original successful branch locally.
There is no assumption that the mean is identity or that all sites are good. -/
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

def rawTopNativeProtectedMatrixMeanJan02(a:Site M.val→TagA)(e:Link M.val)(t:A):Mat2:=
  ∑ b:TagB,(rawBondWeight432 G e b:ℂ) • fundamental (rawConnector432 G (Ut t) a e b)

theorem rawTopNativeProtectedMatrixMeanLiteralJan02(a:Site M.val→TagA)(e:Link M.val)(t:A):
    rawTopNativeProtectedMatrixMeanJan02 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a e t=
    actualOldNativeRawQuaternionMatrixLinear432 (rawBondAverage432 G (Ut t) a e):=by
  unfold rawTopNativeProtectedMatrixMeanJan02 rawBondAverage432 actualAvg
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_smul,actualOldNativeRawQuaternionMatrixQVec432]
  ext i j
  simp [Complex.real_smul,Matrix.smul_apply]

theorem actualOldNativeRawPredictorProtectedSmoothJan02(a:Site M.val→TagA)(e:Link M.val)(b:Link M.val→TagB)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hδQ:(G).δQ≤1)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2))
    (hBond:rawBondOK432 G U a e)
    (i j:Fin 2):
    ContDiffAt ℝ ⊤ (fun t:A=>fundamental (rawPredictor432 G (Ut t) a b hδQ e) i j) 0:=by
  let Q:=rawTopNativeProtectedMatrixMeanJan02 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a e
  have hQ:∀i j,ContDiffAt ℝ ⊤ (fun t:A=>Q t i j) 0:=by
    intro i j
    dsimp [Q,rawTopNativeProtectedMatrixMeanJan02]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply ContDiffAt.sum
    intro b _
    change ContDiffAt ℝ ⊤ ((fun (_:A)=>rawBondWeight432 G e b) • (fun t:A=>fundamental (rawConnector432 G (Ut t) a e b) i j)) 0
    exact (contDiffAt_const (c:=rawBondWeight432 G e b) (x:=(0:A))).smul
      (actualOldNativeRawConnectorProtectedSmoothJan02 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a e b hδ hsmall hL hR i j)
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
  have hnorm:∀t:A,Real.sqrt (ρ t)=‖rawBondAverage432 G (Ut t) a e‖:=by
    intro t
    unfold ρ Q
    rw [rawTopNativeProtectedMatrixMeanLiteralJan02,actualOldNativeRawQuaternionRadius432,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hn:Q 0≠0:=by
    intro hz
    have hnz:=rawBondOKNonzero432 G U a e hδQ hBond
    have hzero:=hnorm 0
    have hρz:ρ 0=0:=by simp [ρ,hz]
    rw [hρz,Real.sqrt_zero,actualOldPhysicalInsertedFieldZero432] at hzero
    exact hnz (norm_eq_zero.mp hzero.symm)
  have hNorm:=rawTopActualNormalizedMeanAtEntrySmooth432 0 Q hQ hn i j
  have hcost0:1-Real.sqrt (ρ 0)<δQ:=by
    rw [hnorm,actualOldPhysicalInsertedFieldZero432]
    exact hBond
  have hcost:ContinuousAt (fun t:A=>1-Real.sqrt (ρ t)) 0:=
    continuousAt_const.sub (Real.continuous_sqrt.continuousAt.comp hρ)
  have hOK:∀ᶠ t in 𝓝 (0:A),rawBondOK432 G (Ut t) a e:=by
    have he:∀ᶠ t in 𝓝 (0:A),1-Real.sqrt (ρ t)<δQ:=
      hcost.eventually_lt continuousAt_const hcost0
    filter_upwards [he] with t ht
    change 1-‖rawBondAverage432 G (Ut t) a e‖<δQ
    rwa [hnorm] at ht
  apply hNorm.congr_of_eventuallyEq
  filter_upwards [hOK] with t ht
  have hnt:=rawBondOKNonzero432 G (Ut t) a e hδQ ht
  unfold rawPredictor432 rawSelectedBond432
  simp only [dif_pos ht]
  rw [←actualOldNativeRawQuaternionMatrixQVec432,normalizedGroupRead]
  unfold normalizedVector
  rw [map_smul,←rawTopNativeProtectedMatrixMeanLiteralJan02 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a e t]
  unfold actualFirstProtectedNormalizedMean432
  change (_ • Q t) i j= ((_ : ℂ) • Q t) i j
  rw [hnorm t]
  simp [Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawPredictorProtectedSmoothJan02
