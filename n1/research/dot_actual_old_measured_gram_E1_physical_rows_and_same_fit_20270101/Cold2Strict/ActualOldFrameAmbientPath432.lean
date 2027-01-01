import ActualOldFramePathEntrySmooth432

/-! Actual selected original frame: joint ambient forward/reverse
matrix input only as a smooth extension of true stored SU2 data.
The physical read reentry is exact and every signed stored
predecessor is preserved. No independent physical reverse draw. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

abbrev ActualOldFrameAmbient432(n:ℕ):= (Link n→Fin 2→Fin 2→ℂ)×(Link n→Fin 2→Fin 2→ℂ)
def actualOldFrameAmbientPhysical432(U:Config n):ActualOldFrameAmbient432 n:=
  (fun e=>fundamental (U e),fun e=>fundamental ((U e)⁻¹))

def actualOldAmbientStepMatrix432(F:ActualOldFrameAmbient432 n)(a:ActualFrameInput n)(x:Site n)(s:Step):Mat2:=
  match s with
  | .inl j=>actualFrameExp (fun c=>a ((x,j),c))*(Matrix.of (F.1 (x,j)))
  | .inr j=> (Matrix.of (F.2 (retreat x j,j)))*actualFrameExp (fun c=>-a ((retreat x j,j),c))

def actualOldAmbientPathMatrix432(F:ActualOldFrameAmbient432 n)(a:ActualFrameInput n)(x:Site n):List Step→Mat2
  | []=>1
  | s::p=>actualOldAmbientStepMatrix432 F a x s*actualOldAmbientPathMatrix432 F a (stepEnd x s) p

theorem actualOldAmbientStepPhysical432(U:Config n)(a:ActualFrameInput n)(x:Site n)(s:Step):
    actualOldAmbientStepMatrix432 (actualOldFrameAmbientPhysical432 U) a x s=
      actualFrameStepMatrix U a x s:=by
  cases s <;> ext i j <;> simp [actualOldAmbientStepMatrix432,actualOldFrameAmbientPhysical432,actualFrameStepMatrix,Matrix.mul_apply]

theorem actualOldAmbientPathPhysical432(U:Config n)(a:ActualFrameInput n)(x:Site n)(p:List Step):
    actualOldAmbientPathMatrix432 (actualOldFrameAmbientPhysical432 U) a x p=
      actualFramePathMatrix U a x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp [actualOldAmbientPathMatrix432,actualFramePathMatrix,
      actualOldAmbientStepPhysical432,ih]

variable {I:Type}[Fintype I]
open XuGap.ActualFrameCompletedProjector851
local notation "E"=>ActualOldFrameAmbient432 n×(ActualFrameInput n×FrameVec I)

theorem actualOldAmbientStepEntrySmooth432(x:Site n)(s:Step)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun p:E=>actualOldAmbientStepMatrix432 p.1 p.2.1 x s i j):=by
  cases s with
  | inl k=>
    change ContDiff ℝ ⊤ (fun p:E=>(actualFrameExp (fun c=>p.2.1 ((x,k),c))*(Matrix.of (p.1.1 (x,k)))) i j)
    apply actualOldMatrixEntryProductSmooth432
    · intro i j
      have h:ContDiff ℝ ⊤ (fun p:E=>fun c:Fin 3=>p.2.1 ((x,k),c)):=by fun_prop
      exact (actualFrameExpEntrySmooth432 i j).comp h
    · intro i j
      change ContDiff ℝ ⊤ (fun p:E=>p.1.1 (x,k) i j)
      fun_prop
  | inr k=>
    change ContDiff ℝ ⊤ (fun p:E=>(Matrix.of (p.1.2 (retreat x k,k))*
      actualFrameExp (fun c=>-p.2.1 ((retreat x k,k),c))) i j)
    apply actualOldMatrixEntryProductSmooth432
    · intro i j
      change ContDiff ℝ ⊤ (fun p:E=>p.1.2 (retreat x k,k) i j)
      fun_prop
    · intro i j
      have h:ContDiff ℝ ⊤ (fun p:E=>fun c:Fin 3=>-p.2.1 ((retreat x k,k),c)):=by fun_prop
      exact (actualFrameExpEntrySmooth432 i j).comp h

theorem actualOldAmbientPathEntrySmooth432(x:Site n)(p:List Step)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun az:E=>actualOldAmbientPathMatrix432 az.1 az.2.1 x p i j):=by
  induction p generalizing x i j with
  | nil=>exact contDiff_const
  | cons s p ih=>
    simp only [actualOldAmbientPathMatrix432]
    apply actualOldMatrixEntryProductSmooth432
    · intro i j
      exact actualOldAmbientStepEntrySmooth432 x s i j
    · intro i j
      exact ih (stepEnd x s) i j

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientPathPhysical432
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientPathEntrySmooth432
