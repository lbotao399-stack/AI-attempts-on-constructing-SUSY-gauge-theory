import Step05ActualNativePureGaugeInput432

/-! Actual finite physical gauge orbit through an arbitrary radial
fine field. The same compact log chart sees exact stored links,
and its true tangent is A + original endpoint gradient. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix ContDiff Topology BigOperators
open Filter
variable {n:ℕ}[NeZero n]
local notation "V"=>Fin 3→ℝ

def rawTopNativeGaugeOrbitFine432(A:ActualFrameInput n)(q:Site n×Fin 3→ℝ)(s:ℝ):Config n:=
  actualOldLocalGaugeField432 (rawTopNativeGaugeCurve432 q s)
    (actualOldPhysicalInsertedField432 (fun _=>1) (s•A))

def rawTopNativeGaugeOrbitFineLog432(A:ActualFrameInput n)(q:Site n×Fin 3→ℝ)(s:ℝ):ActualFrameInput n:=
  fun p=>actualOldCompactLogVector432 (rawTopNativeGaugeOrbitFine432 A q s p.1) p.2

theorem rawTopNativeGaugeOrbitFineZero432(A:ActualFrameInput n)(q:Site n×Fin 3→ℝ)(e:Link n):
    rawTopNativeGaugeOrbitFine432 A q 0 e=1:=by
  simp [rawTopNativeGaugeOrbitFine432,actualOldLocalGaugeField432,rawTopNativeGaugeCurve432,
    actualOldPhysicalInsertedField432,actualOldFrameExpZero432]
  exact actualOldFrameExpZero432

theorem rawTopNativeGaugeOrbitFineEntrySmooth432(A:ActualFrameInput n)(q:Site n×Fin 3→ℝ)(e:Link n):
    ∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (rawTopNativeGaugeOrbitFine432 A q s e) i j) 0:=by
  intro i j
  unfold rawTopNativeGaugeOrbitFine432 actualOldLocalGaugeField432 actualOldPhysicalInsertedField432 rawTopNativeGaugeCurve432
  apply rawTopGroupProductEntrySmoothAt432
  · intro i j
    apply rawTopGroupProductEntrySmoothAt432
    · intro i j
      apply rawTopGroupExpEntrySmoothAt432
      apply contDiffAt_pi';intro c;fun_prop
    · intro i j
      simpa only [mul_one,Pi.smul_apply,smul_eq_mul] using rawTopGroupExpEntrySmoothAt432 0 (fun s:ℝ=>fun c:Fin 3=>s*A (e,c)) (by fun_prop) i j
  · apply rawTopGroupInverseEntrySmoothAt432
    intro i j
    apply rawTopGroupExpEntrySmoothAt432
    apply contDiffAt_pi';intro c;fun_prop

theorem rawTopNativeGaugeOrbitFineReadDerivative432(A:ActualFrameInput n)(q:Site n×Fin 3→ℝ)(e:Link n):
    deriv (fun s=>actualOldQuaternionRead432 (rawTopNativeGaugeOrbitFine432 A q s e)) 0=
      fun c=>A (e,c)+q (e.1,c)-q (advance e.1 e.2,c):=by
  let a:=fun c:Fin 3=>q (e.1,c)
  let b:=fun c:Fin 3=>A (e,c)
  let d:=fun c:Fin 3=>-q (advance e.1 e.2,c)
  let f:=fun s:ℝ=>actualFrameExpGroup (s•a)
  let h:=fun s:ℝ=>actualFrameExpGroup (s•b)
  let g:=fun s:ℝ=>actualFrameExpGroup (s•d)
  have he:(fun s=>rawTopNativeGaugeOrbitFine432 A q s e)=(fun s=>f s*h s*g s):=by
    funext s
    unfold rawTopNativeGaugeOrbitFine432 actualOldLocalGaugeField432 actualOldPhysicalInsertedField432 rawTopNativeGaugeCurve432 f h g
    simp only [mul_one,Pi.smul_apply,smul_eq_mul]
    rw [←actualOldFrameExpGroupNegInv432]
    congr 1
    congr 1
    funext c
    simp [d,mul_neg]
  have hf0:f 0=1:=by simp [f,actualOldFrameExpZero432]
  have hh0:h 0=1:=by simp [h,actualOldFrameExpZero432]
  have hg0:g 0=1:=by simp [g,actualOldFrameExpZero432]
  have hf:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (f s) i j) 0:=fun i j=>rawTopGroupExpEntrySmoothAt432 0 _ (by fun_prop) i j
  have hh:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (h s) i j) 0:=fun i j=>rawTopGroupExpEntrySmoothAt432 0 _ (by fun_prop) i j
  have hg:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (g s) i j) 0:=fun i j=>rawTopGroupExpEntrySmoothAt432 0 _ (by fun_prop) i j
  have hp:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (f s*h s) i j) 0:=fun i j=>rawTopGroupProductEntrySmoothAt432 0 f h hf hh i j
  have hread:(fun s=>actualOldQuaternionRead432 (rawTopNativeGaugeOrbitFine432 A q s e))=
      fun s=>actualOldQuaternionRead432 (f s*h s*g s):=
    congrArg (fun F:ℝ→SU2=>fun s=>actualOldQuaternionRead432 (F s)) he
  rw [hread,actualOldQuaternionReadDerivativeProd432 (fun s=>f s*h s) g (by rw [hf0,hh0,mul_one]) hg0 hp hg,
    actualOldQuaternionReadDerivativeProd432 f h hf0 hh0 hf hh]
  have hd(z:V):deriv (fun s:ℝ=>actualOldQuaternionRead432 (actualFrameExpGroup (s•z))) 0=z:=by
    rw [actualOldQuaternionReadExpDerivative432 _ (by fun_prop) (by simp)]
    simpa using ((hasDerivAt_id (𝕜:=ℝ) 0).smul_const z).deriv
  change deriv (fun s:ℝ=>actualOldQuaternionRead432 (actualFrameExpGroup (s•a))) 0+
    deriv (fun s:ℝ=>actualOldQuaternionRead432 (actualFrameExpGroup (s•b))) 0+
    deriv (fun s:ℝ=>actualOldQuaternionRead432 (actualFrameExpGroup (s•d))) 0=_
  rw [hd,hd,hd]
  funext c
  simp [a,b,d]
  ring

theorem rawTopNativeGaugeOrbitFineLogSmooth432(A:ActualFrameInput n)(q:Site n×Fin 3→ℝ):
    ContDiffAt ℝ ⊤ (rawTopNativeGaugeOrbitFineLog432 A q) 0:=by
  apply contDiffAt_pi.2
  intro p
  exact (contDiffAt_pi.1 (actualOldCompactLogSmoothAtIdentity432 0
    (fun s=>rawTopNativeGaugeOrbitFine432 A q s p.1) (rawTopNativeGaugeOrbitFineZero432 A q p.1)
    (rawTopNativeGaugeOrbitFineEntrySmooth432 A q p.1))) p.2

theorem rawTopNativeGaugeOrbitFineLogDerivative432(A:ActualFrameInput n)(q:Site n×Fin 3→ℝ):
    HasDerivAt (rawTopNativeGaugeOrbitFineLog432 A q)
      (fun p=>A p+q (p.1.1,p.2)-q (advance p.1.1 p.1.2,p.2)) 0:=by
  apply hasDerivAt_pi.2
  intro p
  let u:=fun s=>rawTopNativeGaugeOrbitFine432 A q s p.1
  have h0:u 0=1:=rawTopNativeGaugeOrbitFineZero432 A q p.1
  have hu:=rawTopNativeGaugeOrbitFineEntrySmooth432 A q p.1
  have hl:=actualOldCompactLogSmoothAtIdentity432 0 u h0 hu
  have hd:=actualOldCompactLogReadDerivative432 u h0 hu
  rw [rawTopNativeGaugeOrbitFineReadDerivative432] at hd
  have hh:HasDerivAt (fun s=>actualOldCompactLogVector432 (u s))
      (fun c=>A (p.1,c)+q (p.1.1,c)-q (advance p.1.1 p.1.2,c)) 0:=by
    rw [←hd]
    exact (hl.differentiableAt (by simp)).hasDerivAt
  exact hasDerivAt_pi.1 hh p.2

theorem rawTopNativeGaugeOrbitFineLogExact432(A:ActualFrameInput n)(q:Site n×Fin 3→ℝ):
    ∀ᶠ s in 𝓝 (0:ℝ),actualOldPhysicalInsertedField432 (fun (_:Link n)=>1) (rawTopNativeGaugeOrbitFineLog432 A q s)=
      rawTopNativeGaugeOrbitFine432 A q s:=by
  have hs:∀ᶠ s in 𝓝 (0:ℝ),∀e:Link n,chord (rawTopNativeGaugeOrbitFine432 A q s e)<2:=by
    apply eventually_all.2
    intro e
    have hQ:=rawTopNativeGaugeOrbitFineEntrySmooth432 A q e
    have hre:ContinuousAt (fun s=>(fundamental (rawTopNativeGaugeOrbitFine432 A q s e) 0 0).re) 0:=
      Complex.continuous_re.continuousAt.comp (hQ 0 0).continuousAt
    have hc:ContinuousAt (fun s=>chord (rawTopNativeGaugeOrbitFine432 A q s e)) 0:=by
      simp only [chord,traceReal_eq]
      exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_const.mul hre))
    have he:chord (rawTopNativeGaugeOrbitFine432 A q 0 e)=0:=by
      rw [rawTopNativeGaugeOrbitFineZero432,chord,traceReal_eq,fund_one];norm_num
    exact hc.eventually_lt continuousAt_const (by norm_num [he])
  filter_upwards [hs] with s hs
  funext e
  unfold actualOldPhysicalInsertedField432 rawTopNativeGaugeOrbitFineLog432
  rw [actualOldCompactLogExp432 _ (hs e),mul_one]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeOrbitFineLogDerivative432
