import Step05ActualNativeQuaternionInvDerivative432
import Step05ActualNativeRawRootedFlat432
import Step05ActualNativeColorQuaternionRead432

/-! Exact first quaternion derivative of the actual stored link
physical transport along native signed paths at the identity. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped ContDiff Matrix BigOperators
noncomputable section
set_option maxHeartbeats 800000
variable {n:ℕ}[NeZero n]
local notation "A" => ActualFrameInput n
local notation "V" => actualOldPhysicalInsertedField432 (fun _ :Link n=>(1:SU2))

theorem rawTopNativeFlatLinkZero432(v:A)(e:Link n):V ((0:ℝ) • v) e=1:=by
  rw [zero_smul,actualOldPhysicalInsertedFieldZero432]

theorem rawTopNativeFlatLinkSmooth432(v:A)(e:Link n)(i j:Fin 2):
    ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (V (s • v) e) i j) 0:=by
  have he (s:ℝ):V (s • v) e=actualFrameExpGroup (s • (fun c=>v (e,c))):=by
    simp only [actualOldPhysicalInsertedField432,mul_one]
    rfl
  simp_rw [he]
  exact rawTopGroupExpEntrySmoothAt432 0 _ (by fun_prop) i j

theorem rawTopNativeFlatLinkReadDerivative432(v:A)(e:Link n):
    deriv (fun s:ℝ=>actualOldQuaternionRead432 (V (s • v) e)) 0=fun c=>v (e,c):=by
  have he (s:ℝ):V (s • v) e=actualFrameExpGroup (s • (fun c=>v (e,c))):=by
    simp only [actualOldPhysicalInsertedField432,mul_one]
    rfl
  simp_rw [he]
  rw [actualOldQuaternionReadExpDerivative432 _ (by fun_prop) (by simp)]
  simpa using ((hasDerivAt_id (𝕜:=ℝ) 0).smul_const (fun c:Fin 3=>v (e,c))).deriv

theorem rawTopNativeFlatSignedStepSmooth432(v:A)(x:Site n)(t:Step)(i j:Fin 2):
    ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (stepUnit (V (s • v)) x t) i j) 0:=by
  cases t with
  | inl u=>exact rawTopNativeFlatLinkSmooth432 v (x,u) i j
  | inr u=>
    exact rawTopGroupInverseEntrySmoothAt432 0 (fun s:ℝ=>V (s • v) (retreat x u,u))
      (rawTopNativeFlatLinkSmooth432 v (retreat x u,u)) i j

theorem rawTopNativeFlatSignedStepDerivative432(v:A)(x:Site n)(t:Step):
    deriv (fun s:ℝ=>actualOldQuaternionRead432 (stepUnit (V (s • v)) x t)) 0=
      (fun c=>stepVal (fun e=>v (e,c)) x t):=by
  cases t with
  | inl u=>exact rawTopNativeFlatLinkReadDerivative432 v (x,u)
  | inr u=>
    change deriv (fun s:ℝ=>actualOldQuaternionRead432 ((V (s • v) (retreat x u,u))⁻¹)) 0=_
    rw [actualOldQuaternionReadDerivativeInv432 (fun s:ℝ=>V (s • v) (retreat x u,u)) (rawTopNativeFlatLinkZero432 v (retreat x u,u)) (rawTopNativeFlatLinkSmooth432 v (retreat x u,u)),
      rawTopNativeFlatLinkReadDerivative432]
    rfl

theorem rawTopNativeFlatPathSmooth432(v:A)(x:Site n)(p:List Step)(i j:Fin 2):
    ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (signedTransport (V (s • v)) x p) i j) 0:=by
  induction p generalizing x i j with
  | nil=>exact contDiffAt_const
  | cons t p ih=>
    exact rawTopGroupProductEntrySmoothAt432 0 _ _ (rawTopNativeFlatSignedStepSmooth432 v x t)
      (fun i j=>ih (stepEnd x t) i j) i j

theorem rawTopNativeFlatPathReadDerivative432(v:A)(x:Site n)(p:List Step):
    deriv (fun s:ℝ=>actualOldQuaternionRead432 (signedTransport (V (s • v)) x p)) 0=
      (fun c=>sumSigned (fun e=>v (e,c)) x p):=by
  induction p generalizing x with
  | nil=>simp [signedTransport,sumSigned,deriv_const]; rfl
  | cons t p ih=>
    have h0:stepUnit (V ((0:ℝ) • v)) x t=1:=by
      rw [zero_smul,actualOldPhysicalInsertedFieldZero432]
      cases t <;> simp [stepUnit]
    have hp0:signedTransport (V ((0:ℝ) • v)) (stepEnd x t) p=1:=by
      rw [zero_smul,actualOldPhysicalInsertedFieldZero432,rawTopSignedTransportFlat432]
    simp only [signedTransport]
    rw [actualOldQuaternionReadDerivativeProd432 _ _ h0 hp0 (rawTopNativeFlatSignedStepSmooth432 v x t)
      (rawTopNativeFlatPathSmooth432 v (stepEnd x t) p),
      rawTopNativeFlatSignedStepDerivative432,ih]
    rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFlatPathReadDerivative432
