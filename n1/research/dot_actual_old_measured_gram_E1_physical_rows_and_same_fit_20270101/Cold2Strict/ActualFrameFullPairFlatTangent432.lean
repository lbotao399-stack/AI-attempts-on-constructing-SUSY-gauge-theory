import ActualFrameFlatSignedPathTangent432
import ActualOldFrameFlatReverseSum432
import ActualFramePairChordSquare432

/-! Actual complete physical pair residual first tangent in the
joint input and full frame coordinates. All signed paths and
preliminary inverse are the original physical reads. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

def actualFramePairInputTangent432
    (W:ActualFramePairRoutes n I J)(A:ActualFrameInput n)(x u:I)(o:J):Fin 3→ℝ:=
  fun c=>sumSigned (fun e=>A (e,c)) W.root (W.preliminary x)+
    sumSigned (fun e=>A (e,c)) (W.site x) (W.pair x u o)-
    sumSigned (fun e=>A (e,c)) W.root (W.preliminary u)

theorem actualFramePairMatrixFlatZero432
    (W:ActualFramePairRoutes n I J)(A:ActualFrameInput n)(x u:I)(o:J):
    actualFramePairMatrix (fun _=>1) W ((0:ℝ) • A) x u o=1:=by
  unfold actualFramePairMatrix
  rw [actualFrameFlatPathAtZero432,actualFrameFlatPathAtZero432,actualFrameFlatPathAtZero432,one_mul,one_mul]

theorem actualFramePairMatrixFlatTangent432
    (W:ActualFramePairRoutes n I J)(A:ActualFrameInput n)(x u:I)(o:J)(i j:Fin 2):
    HasDerivAt (fun t:ℝ=>actualFramePairMatrix (fun _=>1) W (t • A) x u o i j)
      (actualFrameLie (actualFramePairInputTangent432 W A x u o) i j) 0:=by
  let F:=fun t:ℝ=>actualFramePathMatrix (fun _=>1) (t • A) W.root (W.preliminary x)
  let P:=fun t:ℝ=>actualFramePathMatrix (fun _=>1) (t • A) (W.site x) (W.pair x u o)
  let G:=fun t:ℝ=>actualFramePathMatrix (fun _=>1) (t • A)
    (endSigned W.root (W.preliminary u)) (reverseGaugeRoute (W.preliminary u))
  have hF:F 0=1:=actualFrameFlatPathAtZero432 A _ _
  have hP:P 0=1:=actualFrameFlatPathAtZero432 A _ _
  have hG:G 0=1:=actualFrameFlatPathAtZero432 A _ _
  have dFP:=actualFrameFlatMulTangent432 F P _ _ hF hP
    (actualFrameFlatPathTangent432 A _ _) (actualFrameFlatPathTangent432 A _ _)
  have hd:=actualFrameFlatMulTangent432 (fun t=>F t*P t) G _ _
    (by rw [hF,hP,one_mul]) hG dFP (actualFrameFlatPathTangent432 A _ _) i j
  convert hd using 1
  · rfl
  · rw [←actualFrameLieAdd432,←actualFrameLieAdd432]
    congr 1
    funext c
    simp [actualFramePairInputTangent432,Pi.add_apply,actualFrameFlatReverseSum432]
    ring

def actualFrameFullPairTangent432
    (W:ActualFramePairRoutes n I J)(A:ActualFrameInput n)(Z:FrameVec I)
    (x u:I)(o:J):Fin 3→ℝ:=
  fun c=>Z (x,c)+actualFramePairInputTangent432 W A x u o c-Z (u,c)

theorem actualFrameFullPairFlatTangent432
    (W:ActualFramePairRoutes n I J)(A:ActualFrameInput n)(Z:FrameVec I)
    (x u:I)(o:J)(i j:Fin 2):
    HasDerivAt (fun t:ℝ=>actualFrameFullPairMatrix432 (fun _=>1) W
      (t • A) (t • Z) x u o i j)
      (actualFrameLie (actualFrameFullPairTangent432 W A Z x u o) i j) 0:=by
  let F:=fun t:ℝ=>actualFrameExp (fun c=>t*Z (x,c))
  let P:=fun t:ℝ=>actualFramePairMatrix (fun _=>1) W (t • A) x u o
  let G:=fun t:ℝ=>actualFrameExp (fun c=>-(t*Z (u,c)))
  have hF:F 0=1:=by simp [F,show (fun _:Fin 3=>(0:ℝ))=0 from rfl,actualFrameExpAtZero432]
  have hP:P 0=1:=actualFramePairMatrixFlatZero432 W A x u o
  have hG:G 0=1:=by simp [G,show (fun _:Fin 3=>(0:ℝ))=0 from rfl,actualFrameExpAtZero432]
  have dF:=actualFrameExpFirstTangent432
    (fun t c=>t*Z (x,c)) (fun c=>Z (x,c)) (by funext c; simp)
    (fun c=>by simpa using (hasDerivAt_id (0:ℝ)).mul_const (Z (x,c)))
  have dG:=actualFrameExpFirstTangent432
    (fun t c=>-(t*Z (u,c))) (fun c=>-Z (u,c)) (by funext c; simp)
    (fun c=>by simpa [mul_neg] using (hasDerivAt_id (0:ℝ)).mul_const (-Z (u,c)))
  have dFP:=actualFrameFlatMulTangent432 F P _ _ hF hP dF
    (actualFramePairMatrixFlatTangent432 W A x u o)
  have hd:=actualFrameFlatMulTangent432 (fun t=>F t*P t) G _ _
    (by rw [hF,hP,one_mul]) hG dFP dG i j
  convert hd using 1
  · simp [actualFrameFullPairMatrix432,F,P,G,Pi.smul_apply,smul_eq_mul]
  · rw [←actualFrameLieAdd432,←actualFrameLieAdd432]
    congr 1

/-- The actual physical iPauli basis has Frobenius pairing 2δ.
Exactly the factor which cancels the 1/2 from the chord Hessian. -/
theorem actualFrameLieFrobenius432 (v w:Fin 3→ℝ):
    (1/2:ℝ)*∑i:Fin 2,∑j:Fin 2,
      ((actualFrameLie v i j).re*(actualFrameLie w i j).re+
       (actualFrameLie v i j).im*(actualFrameLie w i j).im)=
      ∑c:Fin 3,v c*w c:=by
  simp [actualFrameLie,Fin.sum_univ_two,Fin.sum_univ_three,
    Matrix.smul_apply,smul_eq_mul,colorBasis,Complex.mul_re,Complex.mul_im]
  ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFrameFullPairFlatTangent432
#print axioms Step17Source.Occupied.HardTwo.actualFrameLieFrobenius432
