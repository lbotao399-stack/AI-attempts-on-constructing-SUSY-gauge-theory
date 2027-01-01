import Step05ActualNativeJointNoiseQuadratic432
import Step05ActualNativeFlatPathDerivative432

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
set_option maxHeartbeats 1800000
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

theorem rawTopNativeJointNoiseFullQuadratic432(κ rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)(p:Y)(B:RawTopPhysicalPotential432 M.val):
    rawTopOriginalJointNoiseCoeff432 G κ rad a b hδQ
      (rawTopOriginalJointFine432 N M p) (rawTopOriginalJointFrame432 N M p) B 2=
      (κ/2)*∑e:Link M.val,∑c:Fin 3,
        (B e c-deriv (fun s:ℝ=>actualOldQuaternionRead432
          (rawTopNativeJointBondField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ (s • p) e) c) 0)^2:=by
  have heq:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a):=
    he.mono fun a ha y=>(ha y).1
  let W:=fun e (s:ℝ)=>rawTopNativeJointBondField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ (s • p) e
  let U:=fun e (s:ℝ)=>rawTopOriginalPotentialGroup432 B s e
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
  have hU0:∀e,U e 0=1:=by
    intro e
    unfold U rawTopOriginalPotentialGroup432
    simp only [zero_mul]
    exact actualOldFrameExpZero432
  have hU:∀e i j,ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (U e s) i j) 0:=by
    intro e i j
    exact rawTopGroupExpEntrySmoothAt432 0 _ (by fun_prop) i j
  have hUd:∀e,deriv (fun s=>actualOldQuaternionRead432 (U e s)) 0=(fun c=>B e c):=by
    intro e
    unfold U rawTopOriginalPotentialGroup432
    change deriv (fun s:ℝ=>actualOldQuaternionRead432 (actualFrameExpGroup (s • (fun c:Fin 3=>B e c)))) 0=_ 
    rw [actualOldQuaternionReadExpDerivative432 _ (by fun_prop) (by simp)]
    simpa using ((hasDerivAt_id (𝕜:=ℝ) 0).smul_const (fun c:Fin 3=>B e c)).deriv
  let Z:=fun e (s:ℝ)=>U e s*(W e s)⁻¹
  have hZ0:∀e,Z e 0=1:=by intro e; simp [Z,hU0,hW0]
  have hZ:∀e i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (Z e s) i j) 0:=fun e i j=>
    rawTopGroupProductEntrySmoothAt432 0 _ _ (hU e) (rawTopGroupInverseEntrySmoothAt432 0 _ (hW e)) i j
  have hZd:∀e,deriv (fun s=>actualOldQuaternionRead432 (Z e s)) 0=
      (fun c=>B e c)-deriv (fun s=>actualOldQuaternionRead432 (W e s)) 0:=by
    intro e
    unfold Z
    rw [actualOldQuaternionReadDerivativeProd432 _ _ (hU0 e) (by simp [hW0])
       (hU e) (rawTopGroupInverseEntrySmoothAt432 0 _ (hW e)),
       actualOldQuaternionReadDerivativeInv432 _ (hW0 e) (hW e),hUd]
    abel
  let f:=fun e (s:ℝ)=>2-traceReal (fundamental (Z e s))
  have hf:∀e,ContDiffAt ℝ ⊤ (f e) 0:=by
    intro e
    unfold f traceReal Matrix.trace
    simp only [Matrix.diag_apply]
    exact contDiffAt_const.sub (Complex.reCLM.contDiff.contDiffAt.comp _ (ContDiffAt.sum (s:=Finset.univ) fun i _=>hZ e i i))
  have hh:∀e,iteratedDeriv 2 (f e) 0/2=
      ∑c:Fin 3,(B e c-deriv (fun s:ℝ=>actualOldQuaternionRead432 (W e s) c) 0)^2:=by
    intro e
    have h:=rawTopNativeTraceDeficitQuadratic432 (Z e) (hZ0 e) (hZ e)
    rw [←iteratedDeriv_eq_iteratedFDeriv] at h
    change iteratedDeriv 2 (f e) 0/2=_ at h
    rw [h]
    have hs (u:ℝ→SU2)(hu:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (u s) i j) 0) :
        ∀ c:Fin 3,DifferentiableAt ℝ (fun s=>actualOldQuaternionRead432 (u s) c) 0:=by
      intro c
      fin_cases c
      · exact (Complex.imCLM.contDiff.contDiffAt.comp _ (hu 0 1)).differentiableAt (by simp)
      · exact (Complex.reCLM.contDiff.contDiffAt.comp _ (hu 0 1)).differentiableAt (by simp)
      · exact (Complex.imCLM.contDiff.contDiffAt.comp _ (hu 0 0)).differentiableAt (by simp)
    apply Finset.sum_congr rfl
    intro c _
    have hc:=congrFun (hZd e) c
    rw [deriv_pi (hs _ (hZ e)),Pi.sub_apply,deriv_pi (hs _ (hW e))] at hc
    change deriv (fun s=>actualOldQuaternionRead432 (Z e s) c) 0=B e c-deriv (fun s=>actualOldQuaternionRead432 (W e s) c) 0 at hc
    rw [hc]
  have heScalar:rawTopOriginalJointNoiseScalar432 G κ rad a b hδQ
      (rawTopOriginalJointFine432 N M p) (rawTopOriginalJointFrame432 N M p) B=
        (fun s:ℝ=>(κ/2)*∑e:Link M.val,f e s):=by
    funext s
    unfold rawTopOriginalJointNoiseScalar432
    dsimp only
    apply congrArg (fun x:ℝ=>(κ/2)*x)
    apply Finset.sum_congr rfl
    intro e _
    unfold f Z W U
    rw [rawTopNativeJointBondFieldRadial432]
  unfold rawTopOriginalJointNoiseCoeff432
  rw [heScalar,←iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sum (fun e _=>(hf e).of_le (by simp))]
  norm_num [Nat.factorial]
  rw [mul_div_assoc,Finset.sum_div]
  simp_rw [hh]
  rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointNoiseFullQuadratic432
