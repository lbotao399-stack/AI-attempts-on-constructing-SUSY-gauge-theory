import Step05ActualNativeCompactCenterDerivative432
import ActualOldNativeRawUniformGaugeSupport432

/-! Exact logarithmic coordinates of a genuine physical pure
gauge field near its flat identity. Its tangent is the original
stored-link forward incidence, not a fitted additive gauge. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix ContDiff Topology BigOperators
open Filter
noncomputable section
local notation "V" => Fin 3→ℝ
variable {n:ℕ}[NeZero n]

def rawTopNativeGaugeCurve432(q:Site n×Fin 3→ℝ)(s:ℝ)(x:Site n):SU2:=
  actualFrameExpGroup (fun c=>s*q (x,c))

def rawTopNativeGaugePair432(q:Site n×Fin 3→ℝ)(x y:Site n)(s:ℝ):SU2:=
  rawTopNativeGaugeCurve432 q s x*(rawTopNativeGaugeCurve432 q s y)⁻¹

theorem rawTopNativeGaugePairZero432(q:Site n×Fin 3→ℝ)(x y:Site n):rawTopNativeGaugePair432 q x y 0=1:=by
  have he:actualFrameExpGroup (fun _ : Fin 3=>(0:ℝ))=1:=actualOldFrameExpZero432
  simp [rawTopNativeGaugePair432,rawTopNativeGaugeCurve432,he]

theorem rawTopNativeGaugePairRead432(q:Site n×Fin 3→ℝ)(x y:Site n):
    ∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (rawTopNativeGaugePair432 q x y s) i j) 0:=by
  intro i j
  unfold rawTopNativeGaugePair432
  apply rawTopGroupProductEntrySmoothAt432
  · intro i j
    apply rawTopGroupExpEntrySmoothAt432
    apply contDiffAt_pi'
    intro c
    fun_prop
  · apply rawTopGroupInverseEntrySmoothAt432
    intro i j
    apply rawTopGroupExpEntrySmoothAt432
    apply contDiffAt_pi'
    intro c
    fun_prop

theorem rawTopNativeGaugePairReadDerivative432(q:Site n×Fin 3→ℝ)(x y:Site n):
    deriv (fun s=>actualOldQuaternionRead432 (rawTopNativeGaugePair432 q x y s)) 0=
      (fun c=>q (x,c)-q (y,c)):=by
  let a:=fun c:Fin 3=>q (x,c)
  let b:=fun c:Fin 3=>-q (y,c)
  let f:=fun s:ℝ=>actualFrameExpGroup (s • a)
  let g:=fun s:ℝ=>actualFrameExpGroup (s • b)
  have he:rawTopNativeGaugePair432 q x y=(fun s=>f s*g s):=by
    funext s
    unfold rawTopNativeGaugePair432 rawTopNativeGaugeCurve432 f g
    rw [←actualOldFrameExpGroupNegInv432]
    congr 1
    apply congrArg actualFrameExpGroup
    funext c
    simp [b,smul_eq_mul]
  have hf0:f 0=1:=by simp [f,actualOldFrameExpZero432]
  have hg0:g 0=1:=by simp [g,actualOldFrameExpZero432]
  have hs(z:V):ContDiffAt ℝ ⊤ (fun s:ℝ=>s • z) 0:=by fun_prop
  have hd(z:V):deriv (fun s:ℝ=>actualOldQuaternionRead432 (actualFrameExpGroup (s • z))) 0=z:=by
    rw [actualOldQuaternionReadExpDerivative432 _ (hs z) (by simp)]
    simpa using ((hasDerivAt_id (𝕜:=ℝ) 0).smul_const z).deriv
  have hf:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (f s) i j) 0:=fun i j=>
    rawTopGroupExpEntrySmoothAt432 0 _ (hs a) i j
  have hg:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (g s) i j) 0:=fun i j=>
    rawTopGroupExpEntrySmoothAt432 0 _ (hs b) i j
  rw [he,actualOldQuaternionReadDerivativeProd432 f g hf0 hg0 hf hg]
  change deriv (fun s=>actualOldQuaternionRead432 (actualFrameExpGroup (s • a))) 0+
    deriv (fun s=>actualOldQuaternionRead432 (actualFrameExpGroup (s • b))) 0=_
  rw [hd,hd]
  rfl

def rawTopNativeGaugeInput432(q:Site n×Fin 3→ℝ)(s:ℝ):ActualFrameInput n:=
  fun p=>actualOldCompactLogVector432 (rawTopNativeGaugePair432 q p.1.1 (advance p.1.1 p.1.2) s) p.2

theorem rawTopNativeGaugeInputZero432(q:Site n×Fin 3→ℝ):rawTopNativeGaugeInput432 q 0=0:=by
  funext p
  rw [rawTopNativeGaugeInput432,rawTopNativeGaugePairZero432]
  simp [actualOldCompactLogVector432,angle,fund_one]

theorem rawTopNativeGaugeInputDeriv432(q:Site n×Fin 3→ℝ):
    HasDerivAt (rawTopNativeGaugeInput432 q)
      (fun p=>q (p.1.1,p.2)-q (advance p.1.1 p.1.2,p.2)) 0:=by
  apply hasDerivAt_pi.2
  intro p
  let u:=rawTopNativeGaugePair432 q p.1.1 (advance p.1.1 p.1.2)
  have h0:u 0=1:=rawTopNativeGaugePairZero432 _ _ _
  have hu:=rawTopNativeGaugePairRead432 q p.1.1 (advance p.1.1 p.1.2)
  have hl:=actualOldCompactLogSmoothAtIdentity432 0 u h0 hu
  have hd:=actualOldCompactLogReadDerivative432 u h0 hu
  rw [rawTopNativeGaugePairReadDerivative432] at hd
  have hh:HasDerivAt (fun s=>actualOldCompactLogVector432 (u s)) (fun c=>q (p.1.1,c)-q (advance p.1.1 p.1.2,c)) 0:=by
    rw [←hd];exact (hl.differentiableAt (by simp)).hasDerivAt
  exact hasDerivAt_pi.1 hh p.2

theorem rawTopNativeGaugeInputExact432(q:Site n×Fin 3→ℝ):
    ∀ᶠ s in 𝓝 (0:ℝ),actualOldPhysicalInsertedField432 (fun (_:Link n)=>1) (rawTopNativeGaugeInput432 q s)=
      actualOldLocalGaugeField432 (rawTopNativeGaugeCurve432 q s) (fun _=>1):=by
  have hch:∀e:Link n,ContinuousAt (fun s=>chord (rawTopNativeGaugePair432 q e.1 (advance e.1 e.2) s)) 0:=by
    intro e
    apply actualOldCompactChordContinuous432.continuousAt.comp
    unfold rawTopNativeGaugePair432 rawTopNativeGaugeCurve432
    apply ContinuousAt.mul
    · apply actualOldNativeFrameExpGroupContinuous432.continuousAt.comp
      apply continuousAt_pi'
      intro c
      fun_prop
    · apply ContinuousAt.inv
      apply actualOldNativeFrameExpGroupContinuous432.continuousAt.comp
      apply continuousAt_pi'
      intro c
      fun_prop
  have he:∀ᶠ s in 𝓝 (0:ℝ),∀e:Link n,chord (rawTopNativeGaugePair432 q e.1 (advance e.1 e.2) s)<2:=by
    apply eventually_all.2
    intro e
    have hz:chord (rawTopNativeGaugePair432 q e.1 (advance e.1 e.2) 0)=0:=by
      rw [rawTopNativeGaugePairZero432,chord,traceReal_eq,fund_one];norm_num
    exact (hch e).eventually_lt continuousAt_const (by norm_num [hz])
  filter_upwards [he] with s hs
  funext e
  unfold actualOldPhysicalInsertedField432 rawTopNativeGaugeInput432
  rw [actualOldCompactLogExp432 _ (hs e),mul_one]
  simp [actualOldLocalGaugeField432,rawTopNativeGaugePair432]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugePairReadDerivative432
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeInputDeriv432
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeInputExact432
