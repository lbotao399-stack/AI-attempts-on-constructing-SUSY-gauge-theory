import ActualFrameFlatSignedPathTangent432
import ActualFirstProtectedRootFrameMatrixCore432
import ActualOldFrameFlatReverseSum432

/-! Actual physical root-fixed preliminary transport and signed
reverse route derivative on the literal old direct first germ t v.
No averaged sample derivative premise. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativePathEdit948
 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

def actualOldFlatRootFrameGerm432
    (W:ActualFramePairRoutes n I J)(root x:I)(A:ActualFrameInput n)(v:FrameVec I)(t:ℝ):Mat2:=
  actualFrameExp (fun c=>-(t • v) (root,c))*
    actualFrameExp (fun c=>(t • v) (x,c))*
    actualFramePathMatrix (fun _=>1) (t • A) W.root (W.preliminary x)

def actualOldFlatRootInverseGerm432
    (W:ActualFramePairRoutes n I J)(root x:I)(A:ActualFrameInput n)(v:FrameVec I)(t:ℝ):Mat2:=
  actualFramePathMatrix (fun _=>1) (t • A) (endSigned W.root (W.preliminary x))
    (reverseGaugeRoute (W.preliminary x))*
    actualFrameExp (fun c=>-(t • v) (x,c))*
    actualFrameExp (fun c=>(t • v) (root,c))

/-- Signed ordinary physical frame tangent in original iPauli axes.
Its later identification with frameResponse uses actual G/H0 only. -/
def actualOldFlatRootFrameTangent432
    (W:ActualFramePairRoutes n I J)(root x:I)(A:ActualFrameInput n)(v:FrameVec I):Fin 3→ℝ:=
  fun c=>v (x,c)-
    v (root,c)+
    sumSigned (fun e=>A (e,c)) W.root (W.preliminary x)

theorem actualOldFlatRootFrameGermZero432
    (W:ActualFramePairRoutes n I J)(root x:I)(A:ActualFrameInput n)(v:FrameVec I):
    actualOldFlatRootFrameGerm432 W root x A v 0=1:=by
  unfold actualOldFlatRootFrameGerm432
  rw [actualFrameFlatPathAtZero432]
  simp [show (fun _:Fin 3=>(0:ℝ))=0 from rfl,actualFrameExpAtZero432]

theorem actualOldFlatRootInverseGermZero432
    (W:ActualFramePairRoutes n I J)(root x:I)(A:ActualFrameInput n)(v:FrameVec I):
    actualOldFlatRootInverseGerm432 W root x A v 0=1:=by
  unfold actualOldFlatRootInverseGerm432
  rw [actualFrameFlatPathAtZero432]
  simp [show (fun _:Fin 3=>(0:ℝ))=0 from rfl,actualFrameExpAtZero432]

theorem actualOldFlatRootFrameGermTangent432
    (W:ActualFramePairRoutes n I J)(root x:I)(A:ActualFrameInput n)(v:FrameVec I)(i j:Fin 2):
    HasDerivAt (fun t=>actualOldFlatRootFrameGerm432 W root x A v t i j)
      (actualFrameLie (actualOldFlatRootFrameTangent432 W root x A v) i j) 0:=by
  let F:=fun t:ℝ=>actualFrameExp (fun c=>-(t • v) (root,c))
  let G:=fun t:ℝ=>actualFrameExp (fun c=>(t • v) (x,c))
  let P:=fun t:ℝ=>actualFramePathMatrix (fun _=>1) (t • A) W.root (W.preliminary x)
  have hF:F 0=1:=by simp [F,zero_smul,show (fun _:Fin 3=>(0:ℝ))=0 from rfl,actualFrameExpAtZero432]
  have hG:G 0=1:=by simp [G,zero_smul,show (fun _:Fin 3=>(0:ℝ))=0 from rfl,actualFrameExpAtZero432]
  have dF:=actualFrameExpFirstTangent432
    (fun t c=>-(t • v) (root,c))
    (fun c=>-v (root,c))
    (by funext c; simp)
    (fun c=>by simpa [Pi.smul_apply,smul_eq_mul,mul_neg] using (hasDerivAt_id (0:ℝ)).mul_const (-v (root,c)))
  have dG:=actualFrameExpFirstTangent432
    (fun t c=>(t • v) (x,c))
    (fun c=>v (x,c))
    (by funext c; simp)
    (fun c=>by simpa [Pi.smul_apply,smul_eq_mul] using (hasDerivAt_id (0:ℝ)).mul_const (v (x,c)))
  have hFG:=actualFrameFlatMulTangent432 F G _ _ hF hG dF dG
  have h:=actualFrameFlatMulTangent432 (fun t=>F t*G t) P _ _
    (by rw [hF,hG,one_mul]) (actualFrameFlatPathAtZero432 A W.root (W.preliminary x))
    hFG (actualFrameFlatPathTangent432 A W.root (W.preliminary x)) i j
  convert h using 1
  · rfl
  · rw [←actualFrameLieAdd432,←actualFrameLieAdd432]
    congr 1
    funext c
    simp [actualOldFlatRootFrameTangent432,Pi.add_apply] <;> ring

theorem actualOldFlatRootInverseGermTangent432
    (W:ActualFramePairRoutes n I J)(root x:I)(A:ActualFrameInput n)(v:FrameVec I)(i j:Fin 2):
    HasDerivAt (fun t=>actualOldFlatRootInverseGerm432 W root x A v t i j)
      (actualFrameLie (-actualOldFlatRootFrameTangent432 W root x A v) i j) 0:=by
  let P:=fun t:ℝ=>actualFramePathMatrix (fun _=>1) (t • A)
    (endSigned W.root (W.preliminary x)) (reverseGaugeRoute (W.preliminary x))
  let F:=fun t:ℝ=>actualFrameExp (fun c=>-(t • v) (x,c))
  let G:=fun t:ℝ=>actualFrameExp (fun c=>(t • v) (root,c))
  have hF:F 0=1:=by simp [F,zero_smul,show (fun _:Fin 3=>(0:ℝ))=0 from rfl,actualFrameExpAtZero432]
  have hG:G 0=1:=by simp [G,zero_smul,show (fun _:Fin 3=>(0:ℝ))=0 from rfl,actualFrameExpAtZero432]
  have hP:P 0=1:=actualFrameFlatPathAtZero432 A _ _
  have dP:=actualFrameFlatPathTangent432 A (endSigned W.root (W.preliminary x))
    (reverseGaugeRoute (W.preliminary x))
  have dF:=actualFrameExpFirstTangent432
    (fun t c=>-(t • v) (x,c))
    (fun c=>-v (x,c))
    (by funext c; simp)
    (fun c=>by simpa [Pi.smul_apply,smul_eq_mul,mul_neg] using (hasDerivAt_id (0:ℝ)).mul_const (-v (x,c)))
  have dG:=actualFrameExpFirstTangent432
    (fun t c=>(t • v) (root,c))
    (fun c=>v (root,c))
    (by funext c; simp)
    (fun c=>by simpa [Pi.smul_apply,smul_eq_mul] using (hasDerivAt_id (0:ℝ)).mul_const (v (root,c)))
  have dPF:=actualFrameFlatMulTangent432 P F _ _ hP hF dP dF
  have h:=actualFrameFlatMulTangent432 (fun t=>P t*F t) G _ _
    (by rw [hP,hF,one_mul]) hG dPF dG i j
  convert h using 1
  · rfl
  · rw [←actualFrameLieAdd432,←actualFrameLieAdd432]
    congr 1
    funext c
    simp [actualOldFlatRootFrameTangent432,Pi.add_apply,Pi.neg_apply,
      actualFrameFlatReverseSum432]
    ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFlatRootFrameGermTangent432
#print axioms Step17Source.Occupied.HardTwo.actualOldFlatRootInverseGermTangent432
