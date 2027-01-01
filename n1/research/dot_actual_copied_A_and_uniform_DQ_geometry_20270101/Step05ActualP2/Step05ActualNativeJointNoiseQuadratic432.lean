import Step05ActualNativeJointBondGaugeDerivative432
import Step05ActualNativeChordQuadratic432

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

local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ

theorem rawTopNativeJointNoiseQuadratic432(κ rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)(p:Y):
    rawTopOriginalJointNoiseCoeff432 G κ rad a b hδQ
      (rawTopOriginalJointFine432 N M p) (rawTopOriginalJointFrame432 N M p) 0 2=
      (κ/2)*∑e:Link M.val,∑c:Fin 3,
        (deriv (fun s:ℝ=>actualOldQuaternionRead432
          (rawTopNativeJointBondField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ (s • p) e) c) 0)^2:=by
  have heq:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a):=
    he.mono fun a ha y=>(ha y).1
  let W:=fun e (s:ℝ)=>rawTopNativeJointBondField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ (s • p) e
  have hc:∀y,rawTopOriginalCenter432 G rad U0 y=1:=by
    intro y
    have hh:=heq.self_of_nhds y
    simpa [actualOldPhysicalInsertedFieldZero432,hψ0,actualOldFrameExpZero432] using hh
  have hW0:∀e,W e 0=1:=by
    intro e
    unfold W rawTopNativeJointBondField432
    simp only [zero_smul,Pi.zero_apply,actualOldPhysicalInsertedFieldZero432]
    unfold rawTopOriginalJointBond432 rawTopOriginalCenteredBond432
    have hU:V (fun _=>0)=U0:=actualOldPhysicalInsertedFieldZero432 U0
    rw [hU]
    simp [hc,actualOldFrameExpZero432,actualOldNativeRawPredictorFlatValue432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e b hδ hsmall hQpos hδQ]
  have hW:∀e i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (W e s) i j) 0:=by
    intro e i j
    have hh:=rawTopNativeJointBondFieldSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ heq hδ hsmall hQpos e i j
    have hsz:(0:ℝ) • p=0:=zero_smul _ _
    rw [←hsz] at hh
    have hsm:ContDiffAt ℝ ⊤ (fun s:ℝ=>s • p) 0:=by fun_prop
    exact hh.comp (0:ℝ) hsm
  let f:=fun e (s:ℝ)=>2-traceReal (fundamental ((W e s)⁻¹))
  have hf:∀e,ContDiffAt ℝ ⊤ (f e) 0:=by
    intro e
    have hh:=rawTopGroupInverseEntrySmoothAt432 0 (W e) (hW e)
    unfold f traceReal Matrix.trace
    simp only [Matrix.diag_apply]
    exact contDiffAt_const.sub (Complex.reCLM.contDiff.contDiffAt.comp _ (ContDiffAt.sum (s:=Finset.univ) fun i _=>hh i i))
  have hh:∀e,iteratedDeriv 2 (f e) 0/2=
      ∑c:Fin 3,(deriv (fun s:ℝ=>actualOldQuaternionRead432 (W e s) c) 0)^2:=by
    intro e
    have h:=rawTopNativeTraceDeficitQuadratic432 (fun s=>(W e s)⁻¹) (by simp [hW0])
      (rawTopGroupInverseEntrySmoothAt432 0 (W e) (hW e))
    rw [←iteratedDeriv_eq_iteratedFDeriv] at h
    change iteratedDeriv 2 (f e) 0 / 2 = _ at h
    rw [h]
    have hinv:=actualOldQuaternionReadDerivativeInv432 (W e) (hW0 e) (hW e)
    have hs (u:ℝ→SU2)(hu:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (u s) i j) 0) :
        ∀ c:Fin 3,DifferentiableAt ℝ (fun s=>actualOldQuaternionRead432 (u s) c) 0:=by
      intro c
      fin_cases c
      · exact (Complex.imCLM.contDiff.contDiffAt.comp _ (hu 0 1)).differentiableAt (by simp)
      · exact (Complex.reCLM.contDiff.contDiffAt.comp _ (hu 0 1)).differentiableAt (by simp)
      · exact (Complex.imCLM.contDiff.contDiffAt.comp _ (hu 0 0)).differentiableAt (by simp)
    apply Finset.sum_congr rfl
    intro c _
    have hi:=congrFun hinv c
    rw [deriv_pi (hs _ (rawTopGroupInverseEntrySmoothAt432 0 (W e) (hW e))),
      Pi.neg_apply,deriv_pi (hs _ (hW e))] at hi
    change deriv (fun s=>actualOldQuaternionRead432 (W e s)⁻¹ c) 0 = -deriv (fun s=>actualOldQuaternionRead432 (W e s) c) 0 at hi
    rw [hi,neg_sq]
  have heScalar:rawTopOriginalJointNoiseScalar432 G κ rad a b hδQ
      (rawTopOriginalJointFine432 N M p) (rawTopOriginalJointFrame432 N M p) 0=
        (fun s:ℝ=>(κ/2)*∑e:Link M.val,f e s):=by
    funext s
    unfold rawTopOriginalJointNoiseScalar432
    simp only [rawTopOriginalPotentialGroup432,Pi.zero_apply,mul_zero,actualOldFrameExpZero432,one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    unfold f W
    rw [rawTopNativeJointBondFieldRadial432]
    rw [show actualFrameExpGroup (fun _ : Fin 3=>(0:ℝ))=1 from actualOldFrameExpZero432,one_mul]
  unfold rawTopOriginalJointNoiseCoeff432
  rw [heScalar,←iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sum (fun e _=>(hf e).of_le (by simp))]
  norm_num [Nat.factorial]
  rw [mul_div_assoc,Finset.sum_div]
  simp_rw [hh]
  rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointNoiseQuadratic432
