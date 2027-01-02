import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.CStarAlgebra.Classes
import ActualOldNativeLocalPathJetDeltaRebound432
import ActualFrameFlatSignedPathTangent432
/-! Literal first jet of the original actual stored-link exponential input
path, at an arbitrary physical background. Entrywise derivative uses the
same true positive/negative stored read of pathJet. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
def actualOldPhysicalLieInput432(b:ActualFrameInput n):Link n→Mat2:=
  fun e=>actualFrameLie (fun c=>b (e,c))

theorem actualOldMatrixProductEntryTangent432
    (F G:ℝ→Mat2)(V W:Mat2)
    (dF:∀i j,HasDerivAt (fun t=>F t i j) (V i j) 0)
    (dG:∀i j,HasDerivAt (fun t=>G t i j) (W i j) 0)
    (i j:Fin 2):
    HasDerivAt (fun t=>(F t*G t) i j) ((V*G 0+F 0*W) i j) 0:=by
  have h:HasDerivAt (fun t=>∑k:Fin 2,F t i k*G t k j)
      (∑k:Fin 2,(V i k*G 0 k j+F 0 i k*W k j)) 0:=by
    apply HasDerivAt.fun_sum
    intro k _
    exact (dF i k).mul (dG k j)
  simpa only [Finset.sum_add_distrib,Matrix.add_apply,Matrix.mul_apply] using h

theorem actualOldPhysicalStepJetZero432(U:Config n)(b:ActualFrameInput n)(x:Site n)(s:Step):
    actualFrameStepMatrix U ((0:ℝ) • b) x s=stepJet U (actualOldPhysicalLieInput432 b) x s 0:=by
  cases s <;> simp [actualFrameStepMatrix,stepJet,actualFrameExpAtZero432,zero_smul,
    show (fun _:Fin 3=>(0:ℝ))=0 from rfl]

theorem actualOldPhysicalStepJetOne432(U:Config n)(b:ActualFrameInput n)(x:Site n)(s:Step)(i j:Fin 2):
    HasDerivAt (fun t:ℝ=>actualFrameStepMatrix U (t • b) x s i j)
      (stepJet U (actualOldPhysicalLieInput432 b) x s 1 i j) 0:=by
  rcases s with k|k
  · have dF:=actualFrameExpFirstTangent432
      (fun t:ℝ=>fun c:Fin 3=>t*b ((x,k),c)) (fun c=>b ((x,k),c))
      (by funext c; simp) (fun c=>by simpa using (hasDerivAt_id (0:ℝ)).mul_const (b ((x,k),c)))
    have h:=actualOldMatrixProductEntryTangent432 (fun t:ℝ=>actualFrameExp (fun c=>t*b ((x,k),c)))
      (fun _=>fundamental (U (x,k))) _ 0 dF (fun i j=>by simpa using
        (hasDerivAt_const (0:ℝ) (fundamental (U (x,k)) i j))) i j
    simpa [actualFrameStepMatrix,stepJet,actualOldPhysicalLieInput432,Pi.smul_apply,smul_eq_mul] using h
  · have dG:=actualFrameExpFirstTangent432
      (fun t:ℝ=>fun c:Fin 3=>-(t*b ((retreat x k,k),c))) (fun c=>-b ((retreat x k,k),c))
      (by funext c; simp) (fun c=>by simpa [mul_neg] using (hasDerivAt_id (0:ℝ)).mul_const (-b ((retreat x k,k),c)))
    have h:=actualOldMatrixProductEntryTangent432 (fun _=>fundamental ((U (retreat x k,k))⁻¹))
      (fun t:ℝ=>actualFrameExp (fun c=>-(t*b ((retreat x k,k),c)))) 0 _ (fun i j=>by simpa using
        (hasDerivAt_const (0:ℝ) (fundamental ((U (retreat x k,k))⁻¹) i j))) dG i j
    have he:(fun c:Fin 3=>-b ((retreat x k,k),c))=-(fun c:Fin 3=>b ((retreat x k,k),c)):=rfl
    simpa [actualFrameStepMatrix,stepJet,actualOldPhysicalLieInput432,Pi.smul_apply,smul_eq_mul,
      he,actualFrameLieNeg432] using h

theorem actualOldPhysicalPathJetZero432(U:Config n)(b:ActualFrameInput n)(x:Site n)(p:List Step):
    actualFramePathMatrix U ((0:ℝ) • b) x p=pathJet U (actualOldPhysicalLieInput432 b) x p 0:=by
  induction p generalizing x with
  | nil=>simp [actualFramePathMatrix,pathJet]
  | cons s p ih=>rw [actualFramePathMatrix,actualOldPathJetConsZero432,actualOldPhysicalStepJetZero432,ih]

theorem actualOldPhysicalPathJetOne432(U:Config n)(b:ActualFrameInput n)(x:Site n)(p:List Step)(i j:Fin 2):
    HasDerivAt (fun t:ℝ=>actualFramePathMatrix U (t • b) x p i j)
      (pathJet U (actualOldPhysicalLieInput432 b) x p 1 i j) 0:=by
  induction p generalizing x i j with
  | nil=>simpa [actualFramePathMatrix,pathJet] using (hasDerivAt_const (0:ℝ) ((1:Mat2) i j))
  | cons s p ih=>
    have h:=actualOldMatrixProductEntryTangent432
      (fun t=>actualFrameStepMatrix U (t • b) x s)
      (fun t=>actualFramePathMatrix U (t • b) (stepEnd x s) p)
      _ _ (actualOldPhysicalStepJetOne432 U b x s) (ih (stepEnd x s)) i j
    rw [actualOldPhysicalStepJetZero432,actualOldPhysicalPathJetZero432] at h
    rw [actualOldPathJetConsOne432,add_comm]
    exact h
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalPathJetZero432
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalPathJetOne432
