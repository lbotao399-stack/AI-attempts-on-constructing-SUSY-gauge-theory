import ActualOldAmbientProtectedRootSmooth432

/-! Fixed-U actual protected root frames and true complete J-fold
connector mean smooth in the literal physical input and frame
coordinates. No derivative or source fit added. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "G"=>ActualOldFrameAmbient432 n
local notation "E"=>G×(ActualFrameInput n×FrameVec I)

local notation "F"=>G×(ActualFrameInput n×(FrameVec I×FrameVec I))
variable {L J:ℕ}
set_option maxHeartbeats 1000000 in
theorem actualOldAmbientProtectedConnectorSampleEntrySmooth432
    (rL rR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)(r0:I)(axis:Fin 4)
    (member:ActualFirstVariableOffsetChoice L J→I)(d:ActualFirstVariableOffsetChoice L J)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun az:F=>(actualOldAmbientProtectedRootFrame432 az.1 rL lift σL az.2.1 az.2.2.1 r0 (member d)*
      actualOldAmbientPathMatrix432 az.1 az.2.1 (endSigned rL (canonicalRoute (actualFirstVariableOffset L J d)))
        (List.replicate L (.inl axis))*
      actualOldAmbientProtectedRootInverse432 az.1 rR lift σR az.2.1 az.2.2.2 r0 (member d)) i j):=by
  let F0:F→Mat2:=fun az=>actualOldAmbientProtectedRootFrame432 az.1 rL lift σL az.2.1 az.2.2.1 r0 (member d)
  let P0:F→Mat2:=fun az=>actualOldAmbientPathMatrix432 az.1 az.2.1 (endSigned rL (canonicalRoute (actualFirstVariableOffset L J d)))
        (List.replicate L (.inl axis))
  let G0:F→Mat2:=fun az=>actualOldAmbientProtectedRootInverse432 az.1 rR lift σR az.2.1 az.2.2.2 r0 (member d)
  have hL:ContDiff ℝ ⊤ (fun az:F=>(az.1,(az.2.1,az.2.2.1))):=by fun_prop
  have hR:ContDiff ℝ ⊤ (fun az:F=>(az.1,(az.2.1,az.2.2.2))):=by fun_prop
  have hF:∀i j,ContDiff ℝ ⊤ (fun az:F=>F0 az i j):=by
    intro i j
    have hh:ContDiff ℝ ⊤ (fun az:E=>actualOldAmbientProtectedRootFrame432 az.1 rL lift σL az.2.1 az.2.2 r0 (member d) i j):=
      actualOldAmbientProtectedRootFrameEntrySmooth432 rL lift σL r0 (member d) i j
    change ContDiff ℝ ⊤ ((fun az:E=>actualOldAmbientProtectedRootFrame432 az.1 rL lift σL az.2.1 az.2.2 r0 (member d) i j) ∘ (fun az:F=>(az.1,(az.2.1,az.2.2.1))))
    exact hh.comp hL
  have hP:∀i j,ContDiff ℝ ⊤ (fun az:F=>P0 az i j):=by
    intro i j
    have hh:ContDiff ℝ ⊤ (fun az:E=>actualOldAmbientPathMatrix432 az.1 az.2.1
        (endSigned rL (canonicalRoute (actualFirstVariableOffset L J d)))
        (List.replicate L (.inl axis)) i j):=
      actualOldAmbientPathEntrySmooth432 _ _ i j
    change ContDiff ℝ ⊤ ((fun az:E=>actualOldAmbientPathMatrix432 az.1 az.2.1 (endSigned rL (canonicalRoute (actualFirstVariableOffset L J d))) (List.replicate L (.inl axis)) i j) ∘ (fun az:F=>(az.1,(az.2.1,az.2.2.1))))
    exact hh.comp hL
  have hG:∀i j,ContDiff ℝ ⊤ (fun az:F=>G0 az i j):=by
    intro i j
    have hh:ContDiff ℝ ⊤ (fun az:E=>actualOldAmbientProtectedRootInverse432 az.1 rR lift σR az.2.1 az.2.2 r0 (member d) i j):=
      actualOldAmbientProtectedRootInverseEntrySmooth432 rR lift σR r0 (member d) i j
    change ContDiff ℝ ⊤ ((fun az:E=>actualOldAmbientProtectedRootInverse432 az.1 rR lift σR az.2.1 az.2.2 r0 (member d) i j) ∘ (fun az:F=>(az.1,(az.2.1,az.2.2.2))))
    exact hh.comp hR
  exact actualOldMatrixEntryProductSmooth432 (fun az=>F0 az*P0 az) G0
    (actualOldMatrixEntryProductSmooth432 F0 P0 hF hP) hG i j

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientProtectedConnectorSampleEntrySmooth432
