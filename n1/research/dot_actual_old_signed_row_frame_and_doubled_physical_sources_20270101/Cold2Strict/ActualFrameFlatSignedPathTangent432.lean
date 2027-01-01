import ActualFrameExpFirstTangent432

/-! First derivative through the actual stored signed path in the
flat reference field. Negative steps read the stored predecessor.
No replacement by an independent path coefficient. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

theorem actualFrameLieAdd432 (v w:Fin 3→ℝ):
    actualFrameLie (v+w)=actualFrameLie v+actualFrameLie w:=by
  ext i j
  simp [actualFrameLie,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,
    add_mul,Finset.sum_add_distrib]

theorem actualFrameLieNeg432 (v:Fin 3→ℝ):
    actualFrameLie (-v)= -actualFrameLie v:=by
  ext i j
  simp [actualFrameLie,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

/-- Entrywise product rule specialized to two true flat germs.
No matrix norm or scalar-field multiplication ambiguity. -/
theorem actualFrameFlatMulTangent432
    (F G:ℝ→Mat2)(V W:Mat2)(hF:F 0=1)(hG:G 0=1)
    (dF:∀i j,HasDerivAt (fun t=>F t i j) (V i j) 0)
    (dG:∀i j,HasDerivAt (fun t=>G t i j) (W i j) 0)
    (i j:Fin 2):
    HasDerivAt (fun t=>(F t*G t) i j) ((V+W) i j) 0:=by
  have h:HasDerivAt (fun t=>∑k:Fin 2,F t i k*G t k j)
      (∑k:Fin 2,(V i k*G 0 k j+F 0 i k*W k j)) 0:=by
    apply HasDerivAt.fun_sum
    intro k _
    exact (dF i k).mul (dG k j)
  rw [hF,hG,Finset.sum_add_distrib] at h
  change HasDerivAt (fun t=>(F t*G t) i j)
    ((V*(1:Mat2)) i j+((1:Mat2)*W) i j) 0 at h
  simpa using h

theorem actualFrameFlatStepAtZero432
    (A:ActualFrameInput n)(x:Site n)(s:Step):
    actualFrameStepMatrix (fun _=>1) ((0:ℝ) • A) x s=1:=by
  rcases s with j|j
  all_goals simp [actualFrameStepMatrix,actualFrameExpAtZero432,
    zero_smul,inv_one,fund_one,show (fun _:Fin 3=>(0:ℝ))=0 from rfl]

set_option backward.isDefEq.respectTransparency false in
theorem actualFrameFlatStepTangent432
    (A:ActualFrameInput n)(x:Site n)(s:Step)(i j:Fin 2):
    HasDerivAt (fun t:ℝ=>actualFrameStepMatrix (fun _=>1) (t • A) x s i j)
      (actualFrameLie (fun c=>stepVal (fun e=>A (e,c)) x s) i j) 0:=by
  rcases s with k|k
  · have hd:=actualFrameExpFirstTangent432
      (fun t:ℝ=>fun c:Fin 3=>t*A ((x,k),c)) (fun c=>A ((x,k),c))
      (by funext c; simp) (fun c=>by simpa using (hasDerivAt_id (0:ℝ)).mul_const (A ((x,k),c))) i j
    simpa [actualFrameStepMatrix,stepVal,Pi.smul_apply,smul_eq_mul,fund_one] using hd
  · have hd:=actualFrameExpFirstTangent432
      (fun t:ℝ=>fun c:Fin 3=>-(t*A ((retreat x k,k),c))) (fun c=>-A ((retreat x k,k),c))
      (by funext c; simp) (fun c=>by simpa [mul_neg] using (hasDerivAt_id (0:ℝ)).mul_const (-A ((retreat x k,k),c))) i j
    simpa [actualFrameStepMatrix,stepVal,Pi.smul_apply,smul_eq_mul,inv_one,fund_one] using hd

theorem actualFrameFlatPathAtZero432
    (A:ActualFrameInput n)(x:Site n)(p:List Step):
    actualFramePathMatrix (fun _=>1) ((0:ℝ) • A) x p=1:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    rw [actualFramePathMatrix,actualFrameFlatStepAtZero432,ih,one_mul]

theorem actualFrameFlatPathTangent432
    (A:ActualFrameInput n)(x:Site n)(p:List Step)(i j:Fin 2):
    HasDerivAt (fun t:ℝ=>actualFramePathMatrix (fun _=>1) (t • A) x p i j)
      (actualFrameLie (fun c=>sumSigned (fun e=>A (e,c)) x p) i j) 0:=by
  induction p generalizing x i j with
  | nil=>
    simpa [actualFramePathMatrix,sumSigned,actualFrameLie] using
      (hasDerivAt_const (0:ℝ) ((1:Mat2) i j))
  | cons s p ih=>
    have h:=actualFrameFlatMulTangent432
      (fun t=>actualFrameStepMatrix (fun _=>1) (t • A) x s)
      (fun t=>actualFramePathMatrix (fun _=>1) (t • A) (stepEnd x s) p)
      (actualFrameLie (fun c=>stepVal (fun e=>A (e,c)) x s))
      (actualFrameLie (fun c=>sumSigned (fun e=>A (e,c)) (stepEnd x s) p))
      (actualFrameFlatStepAtZero432 A x s)
      (actualFrameFlatPathAtZero432 A (stepEnd x s) p)
      (actualFrameFlatStepTangent432 A x s) (ih (stepEnd x s)) i j
    have he:actualFrameLie (fun c=>sumSigned (fun e=>A (e,c)) x (s::p))=
        actualFrameLie (fun c=>stepVal (fun e=>A (e,c)) x s)+
        actualFrameLie (fun c=>sumSigned (fun e=>A (e,c)) (stepEnd x s) p):=by
      rw [←actualFrameLieAdd432]
      rfl
    rw [he]
    exact h

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFrameFlatPathTangent432
