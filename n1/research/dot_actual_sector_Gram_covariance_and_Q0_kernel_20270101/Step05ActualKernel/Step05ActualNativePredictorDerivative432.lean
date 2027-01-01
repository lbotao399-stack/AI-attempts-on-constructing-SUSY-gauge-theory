import Step05ActualNativeRawPredictorFlatSmooth432
import Step05ActualNativeColorQuaternionRead432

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

theorem rawTopNativeRawPredictorMeanIdentityNear432 (a:Site M.val→TagA)(e:Link M.val)(b:Link M.val→TagB)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(hδQ:(G).δQ≤1):
    let Q:=rawTopNativeMatrixMean432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e
    let ρ:=fun t:A=>(Matrix.trace (star (Q t)*Q t)).re/2
    (∀i j,ContDiffAt ℝ ⊤ (fun t:A=>Q t i j) 0) ∧ Q 0=1 ∧ ρ 0=1 ∧
    ContDiffAt ℝ ⊤ (fun t:A=>(Real.sqrt (ρ t))⁻¹) 0 ∧
    (∀ᶠ t in 𝓝 (0:A),fundamental (rawPredictor432 G (V t) a b hδQ e)=
      ((Real.sqrt (ρ t))⁻¹:ℝ) • Q t):=by
  intro Q ρ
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
  have hρ:ContDiffAt ℝ ⊤ ρ 0:=by
    have he:ρ=(fun t:A=>(∑u:Fin 2,∑v:Fin 2,((Q t v u).re^2+(Q t v u).im^2))/2):=by
      funext t
      simp [ρ,Matrix.trace,Matrix.mul_apply,Matrix.star_apply,Complex.mul_re,pow_two]
    rw [he]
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
  have hsqrt:=hρ.sqrt (by simp [hρ0])
  have hInv:ContDiffAt ℝ ⊤ (fun t:A=>(Real.sqrt (ρ t))⁻¹) 0:=hsqrt.inv (by simp [hρ0])
  have hcost:ContinuousAt (fun t:A=>1-Real.sqrt (ρ t)) 0:=
    continuousAt_const.sub (Real.continuous_sqrt.continuousAt.comp hρ.continuousAt)
  have hOK:∀ᶠ t in 𝓝 (0:A),rawBondOK432 G (V t) a e:=by
    have he:∀ᶠ t in 𝓝 (0:A),1-Real.sqrt (ρ t)<δQ:=
      hcost.eventually_lt continuousAt_const (by simpa [hρ0] using hQpos)
    filter_upwards [he] with t ht
    change 1-‖rawBondAverage432 G (V t) a e‖<δQ
    rwa [hnorm] at ht
  refine ⟨hQ,hQ0,hρ0,hInv,?_⟩
  filter_upwards [hOK] with t ht
  have hnt:=rawBondOKNonzero432 G (V t) a e hδQ ht
  unfold rawPredictor432 rawSelectedBond432
  simp only [dif_pos ht]
  rw [←actualOldNativeRawQuaternionMatrixQVec432,normalizedGroupRead]
  unfold normalizedVector
  rw [map_smul,←rawTopNativeMatrixMeanLiteral432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e t,hnorm]

def rawTopNativeMatrixReadVec432(Q:Mat2):Fin 3→ℝ:=
  ![(Q 0 1).im,(Q 0 1).re,(Q 0 0).im]

theorem rawTopNativeMatrixReadMean432(a:Site M.val→TagA)(e:Link M.val)(t:A):
    rawTopNativeMatrixReadVec432 (rawTopNativeMatrixMean432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e t)=
    ∑d:TagB,rawBondWeight432 G e d • actualOldQuaternionRead432 (rawConnector432 G (V t) a e d):=by
  funext c
  fin_cases c <;> simp [rawTopNativeMatrixReadVec432,rawTopNativeMatrixMean432,actualOldQuaternionRead432,
    Matrix.sum_apply,Matrix.smul_apply,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.re_sum,Complex.im_sum,Finset.sum_apply]

theorem rawTopNativeRawPredictorDerivative432(v:A)
    (a:Site M.val→TagA)(e:Link M.val)(b:Link M.val→TagB)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(hδQ:(G).δQ≤1):
    deriv (fun s:ℝ=>actualOldQuaternionRead432 (rawPredictor432 G (V (s • v)) a b hδQ e)) 0=
      ∑d:TagB,rawBondWeight432 G e d •
        deriv (fun s:ℝ=>actualOldQuaternionRead432 (rawConnector432 G (V (s • v)) a e d)) 0:=by
  let Q:=rawTopNativeMatrixMean432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e
  let ρ:=fun t:A=>(Matrix.trace (star (Q t)*Q t)).re/2
  obtain ⟨hQ,hQ0,hρ0,hInv,hEq⟩:=rawTopNativeRawPredictorMeanIdentityNear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e b hδ hsmall hQpos hδQ
  have hs:ContDiffAt ℝ ⊤ (fun s:ℝ=>s • v) 0:=by fun_prop
  have hs0:(0:ℝ) • v=0:=zero_smul _ _
  have ht:Tendsto (fun s:ℝ=>s • v) (𝓝 0) (𝓝 0):=by simpa [hs0] using hs.continuousAt.tendsto
  let u:=fun (d:TagB)(s:ℝ)=>actualOldQuaternionRead432 (rawConnector432 G (V (s • v)) a e d)
  let α:=fun s:ℝ=>(Real.sqrt (ρ (s • v)))⁻¹
  have hα:ContDiffAt ℝ ⊤ α 0:=by
    have hh:=hInv
    change ContDiffAt ℝ ⊤ (fun t:A=>(Real.sqrt (ρ t))⁻¹) 0 at hh
    rw [←hs0] at hh
    change ContDiffAt ℝ ⊤ ((fun t:A=>(Real.sqrt (ρ t))⁻¹) ∘ (fun s:ℝ=>s • v)) 0
    exact hh.comp (0:ℝ) hs
  change ρ 0=1 at hρ0
  have hα0:α 0=1:=by simp [α,hs0,hρ0]
  have hu:∀d,ContDiffAt ℝ ⊤ (u d) 0:=by
    intro d
    apply contDiffAt_pi'
    intro c
    have hh:=fun i j=>actualOldNativeRawConnectorFlatSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e d hδ hsmall i j
    have hEntry:∀i j,ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (rawConnector432 G (V (s • v)) a e d) i j) 0:=by
      intro i j
      have h:=hh i j
      rw [←hs0] at h
      exact h.comp (0:ℝ) hs
    fin_cases c
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ (hEntry 0 1)
    · exact Complex.reCLM.contDiff.contDiffAt.comp _ (hEntry 0 1)
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ (hEntry 0 0)
  have hu0:∀d,u d 0=0:=by
    intro d
    unfold u
    rw [hs0,actualOldPhysicalInsertedFieldZero432,actualOldNativeRawConnectorFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e d hδ hsmall]
    funext c
    fin_cases c <;> simp [actualOldQuaternionRead432,fund_one]
  let W:=fun s:ℝ=>∑d:TagB,rawBondWeight432 G e d • u d s
  have hW0:W 0=0:=by simp [W,hu0]
  have hWd:HasDerivAt W (∑d:TagB,rawBondWeight432 G e d • deriv (u d) 0) 0:=by
    apply HasDerivAt.fun_sum
    intro d _
    have hd:=((hu d).differentiableAt (by simp)).hasDerivAt.const_smul (rawBondWeight432 G e d)
    have heq:(rawBondWeight432 G e d • u d)=(fun s:ℝ=>rawBondWeight432 G e d • u d s):=by funext s; rfl
    rwa [heq] at hd
  have hEq':(fun s:ℝ=>actualOldQuaternionRead432 (rawPredictor432 G (V (s • v)) a b hδQ e))=ᶠ[𝓝 0]
      (fun s=>α s • W s):=by
    filter_upwards [ht.eventually hEq] with s h
    change fundamental (rawPredictor432 G (V (s • v)) a b hδQ e)=α s • Q (s • v) at h
    change rawTopNativeMatrixReadVec432 (fundamental (rawPredictor432 G (V (s • v)) a b hδQ e))=_
    rw [h]
    have he:rawTopNativeMatrixReadVec432 (α s • Q (s • v))=α s • rawTopNativeMatrixReadVec432 (Q (s • v)):=by
      funext c
      fin_cases c <;> simp [rawTopNativeMatrixReadVec432,Matrix.smul_apply,Complex.real_smul,Complex.mul_re,Complex.mul_im]
    rw [he,rawTopNativeMatrixReadMean432]
  rw [hEq'.deriv_eq]
  have hd:=((hα.differentiableAt (by simp)).hasDerivAt.smul hWd).deriv
  have heq:(α • W)=(fun s:ℝ=>α s • W s):=by funext s; rfl
  rw [heq] at hd
  simpa [hW0,hα0,u] using hd

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRawPredictorMeanIdentityNear432

#print axioms Step17Source.Occupied.Marked.rawTopNativeRawPredictorDerivative432
