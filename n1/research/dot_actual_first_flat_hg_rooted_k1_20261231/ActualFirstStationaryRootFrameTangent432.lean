import ActualFrameFlatSignedPathTangent432
import ActualOrdinaryStationaryPredictorJet432

/-! Actual physical root-fixed preliminary transport and signed
reverse route derivative on stationary frame germ t z1+t² z2.
No averaged sample derivative premise. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativePathEdit948
 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

theorem actualFrameFlatReverseSum432 (A:Cochain n)(x:Site n)(p:List Step):
    sumSigned A (endSigned x p) (reverseGaugeRoute p)= -sumSigned A x p:=by
  induction p generalizing x with
  | nil=>simp [reverseGaugeRoute,sumSigned,endSigned]
  | cons s p ih=>
    simp only [reverseGaugeRoute,endSigned,sumSigned,sumSigned_append,
      ih]
    rw [actualGaugeReverseEnd]
    rcases s with j|j
    all_goals simp [stepVal,stepEnd,reverseStep,retreat_advance,advance_retreat] <;> ring

theorem actualOrdinaryFrameGermAtZero432
    (W:ActualFramePairRoutes n I J)(A:ActualFrameInput n):
    actualOrdinaryFrameGerm W A 0=0:=by
  simp [actualOrdinaryFrameGerm]

theorem actualOrdinaryFrameGermSlotTangent432
    (W:ActualFramePairRoutes n I J)(A:ActualFrameInput n)(x:FrameSlot I):
    HasDerivAt (fun t=>actualOrdinaryFrameGerm W A t x)
      (actualOrdinaryFrameLinearJet W A x) 0:=by
  have h:=((hasDerivAt_id (0:ℝ)).mul_const (actualOrdinaryFrameLinearJet W A x)).add
    (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (actualOrdinaryFrameQuadraticJet W A x))
  simpa [actualOrdinaryFrameGerm,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using h

/-- Signed ordinary physical frame tangent in original iPauli axes.
Its later identification with frameResponse uses actual G/H0 only. -/
def actualOrdinaryRootFrameTangent432
    (W:ActualFramePairRoutes n I J)(root x:I)(A:ActualFrameInput n):Fin 3→ℝ:=
  fun c=>actualOrdinaryFrameLinearJet W A (x,c)-
    actualOrdinaryFrameLinearJet W A (root,c)+
    sumSigned (fun e=>A (e,c)) W.root (W.preliminary x)

theorem actualOrdinaryRootedFrameGermZero432
    (W:ActualFramePairRoutes n I J)(root x:I)(A:ActualFrameInput n):
    actualOrdinaryRootedFrameGerm W root x A 0=1:=by
  simp [actualOrdinaryRootedFrameGerm,actualOrdinaryFrameGermAtZero432,
    actualFrameExpAtZero432,actualFrameFlatPathAtZero432]

theorem actualOrdinaryRootedFrameInverseGermZero432
    (W:ActualFramePairRoutes n I J)(root x:I)(A:ActualFrameInput n):
    actualOrdinaryRootedFrameInverseGerm W root x A 0=1:=by
  simp [actualOrdinaryRootedFrameInverseGerm,actualOrdinaryFrameGermAtZero432,
    actualFrameExpAtZero432,actualFrameFlatPathAtZero432]

theorem actualOrdinaryRootedFrameGermTangent432
    (W:ActualFramePairRoutes n I J)(root x:I)(A:ActualFrameInput n)(i j:Fin 2):
    HasDerivAt (fun t=>actualOrdinaryRootedFrameGerm W root x A t i j)
      (actualFrameLie (actualOrdinaryRootFrameTangent432 W root x A) i j) 0:=by
  let F:=fun t:ℝ=>actualFrameExp (fun c=>-actualOrdinaryFrameGerm W A t (root,c))
  let G:=fun t:ℝ=>actualFrameExp (fun c=>actualOrdinaryFrameGerm W A t (x,c))
  let P:=fun t:ℝ=>actualFramePathMatrix (fun _=>1) (t • A) W.root (W.preliminary x)
  have hF:F 0=1:=by simp [F,actualOrdinaryFrameGermAtZero432,actualFrameExpAtZero432]
  have hG:G 0=1:=by simp [G,actualOrdinaryFrameGermAtZero432,actualFrameExpAtZero432]
  have dF:=actualFrameExpFirstTangent432
    (fun t c=>-actualOrdinaryFrameGerm W A t (root,c))
    (fun c=>-actualOrdinaryFrameLinearJet W A (root,c))
    (by simp [actualOrdinaryFrameGermAtZero432])
    (fun c=>(actualOrdinaryFrameGermSlotTangent432 W A (root,c)).neg)
  have dG:=actualFrameExpFirstTangent432
    (fun t c=>actualOrdinaryFrameGerm W A t (x,c))
    (fun c=>actualOrdinaryFrameLinearJet W A (x,c))
    (by simp [actualOrdinaryFrameGermAtZero432])
    (fun c=>actualOrdinaryFrameGermSlotTangent432 W A (x,c))
  have hFG:=actualFrameFlatMulTangent432 F G _ _ hF hG dF dG
  have h:=actualFrameFlatMulTangent432 (fun t=>F t*G t) P _ _
    (by rw [hF,hG,one_mul]) (actualFrameFlatPathAtZero432 A W.root (W.preliminary x))
    hFG (actualFrameFlatPathTangent432 A W.root (W.preliminary x)) i j
  convert h using 1
  · rfl
  · rw [←actualFrameLieAdd432,←actualFrameLieAdd432]
    congr 1
    funext c
    simp [actualOrdinaryRootFrameTangent432,Pi.add_apply]
    ring

theorem actualOrdinaryRootedFrameInverseGermTangent432
    (W:ActualFramePairRoutes n I J)(root x:I)(A:ActualFrameInput n)(i j:Fin 2):
    HasDerivAt (fun t=>actualOrdinaryRootedFrameInverseGerm W root x A t i j)
      (actualFrameLie (-actualOrdinaryRootFrameTangent432 W root x A) i j) 0:=by
  let P:=fun t:ℝ=>actualFramePathMatrix (fun _=>1) (t • A)
    (endSigned W.root (W.preliminary x)) (reverseGaugeRoute (W.preliminary x))
  let F:=fun t:ℝ=>actualFrameExp (fun c=>-actualOrdinaryFrameGerm W A t (x,c))
  let G:=fun t:ℝ=>actualFrameExp (fun c=>actualOrdinaryFrameGerm W A t (root,c))
  have hF:F 0=1:=by simp [F,actualOrdinaryFrameGermAtZero432,actualFrameExpAtZero432]
  have hG:G 0=1:=by simp [G,actualOrdinaryFrameGermAtZero432,actualFrameExpAtZero432]
  have hP:P 0=1:=actualFrameFlatPathAtZero432 A _ _
  have dP:=actualFrameFlatPathTangent432 A (endSigned W.root (W.preliminary x))
    (reverseGaugeRoute (W.preliminary x))
  have dF:=actualFrameExpFirstTangent432
    (fun t c=>-actualOrdinaryFrameGerm W A t (x,c))
    (fun c=>-actualOrdinaryFrameLinearJet W A (x,c))
    (by simp [actualOrdinaryFrameGermAtZero432])
    (fun c=>(actualOrdinaryFrameGermSlotTangent432 W A (x,c)).neg)
  have dG:=actualFrameExpFirstTangent432
    (fun t c=>actualOrdinaryFrameGerm W A t (root,c))
    (fun c=>actualOrdinaryFrameLinearJet W A (root,c))
    (by simp [actualOrdinaryFrameGermAtZero432])
    (fun c=>actualOrdinaryFrameGermSlotTangent432 W A (root,c))
  have dPF:=actualFrameFlatMulTangent432 P F _ _ hP hF dP dF
  have h:=actualFrameFlatMulTangent432 (fun t=>P t*F t) G _ _
    (by rw [hP,hF,one_mul]) hG dPF dG i j
  convert h using 1
  · rfl
  · rw [←actualFrameLieAdd432,←actualFrameLieAdd432]
    congr 1
    funext c
    simp [actualOrdinaryRootFrameTangent432,Pi.add_apply,Pi.neg_apply,
      actualFrameFlatReverseSum432]
    ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryRootedFrameGermTangent432
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryRootedFrameInverseGermTangent432
