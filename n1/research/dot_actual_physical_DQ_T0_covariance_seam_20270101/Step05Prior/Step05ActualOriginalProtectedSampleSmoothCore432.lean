import Step05ActualOriginalProtectedRootSmoothCore432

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
local notation "E"=>ActualFrameInput n×FrameVec I

local notation "F"=>ActualFrameInput n×(FrameVec I×FrameVec I)
variable {L J:ℕ}
set_option maxHeartbeats 1000000 in
theorem actualOldProtectedConnectorSampleEntrySmooth432(U:Config n)
    (rL rR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)(r0:I)(axis:Fin 4)
    (member:ActualFirstVariableOffsetChoice L J→I)(d:ActualFirstVariableOffsetChoice L J)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun az:F=>(actualFirstProtectedRootFrameMatrix432 U rL lift σL az.1 az.2.1 r0 (member d)*
      actualFramePathMatrix U az.1 (endSigned rL (canonicalRoute (actualFirstVariableOffset L J d)))
        (List.replicate L (.inl axis))*
      actualFirstProtectedRootFrameInverse432 U rR lift σR az.1 az.2.2 r0 (member d)) i j):=by
  let F0:F→Mat2:=fun az=>actualFirstProtectedRootFrameMatrix432 U rL lift σL az.1 az.2.1 r0 (member d)
  let P0:F→Mat2:=fun az=>actualFramePathMatrix U az.1 (endSigned rL (canonicalRoute (actualFirstVariableOffset L J d)))
        (List.replicate L (.inl axis))
  let G0:F→Mat2:=fun az=>actualFirstProtectedRootFrameInverse432 U rR lift σR az.1 az.2.2 r0 (member d)
  have hL:ContDiff ℝ ⊤ (fun az:F=>(az.1,az.2.1)):=by fun_prop
  have hR:ContDiff ℝ ⊤ (fun az:F=>(az.1,az.2.2)):=by fun_prop
  have hF:∀i j,ContDiff ℝ ⊤ (fun az:F=>F0 az i j):=by
    intro i j
    have hh:ContDiff ℝ ⊤ (fun az:E=>actualFirstProtectedRootFrameMatrix432 U rL lift σL az.1 az.2 r0 (member d) i j):=
      actualOldProtectedRootFrameEntrySmooth432 U rL lift σL r0 (member d) i j
    change ContDiff ℝ ⊤ ((fun az:E=>actualFirstProtectedRootFrameMatrix432 U rL lift σL az.1 az.2 r0 (member d) i j) ∘ (fun az:F=>(az.1,az.2.1)))
    exact hh.comp hL
  have hP:∀i j,ContDiff ℝ ⊤ (fun az:F=>P0 az i j):=by
    intro i j
    have hh:ContDiff ℝ ⊤ (fun az:E=>actualFramePathMatrix U az.1
        (endSigned rL (canonicalRoute (actualFirstVariableOffset L J d)))
        (List.replicate L (.inl axis)) i j):=
      actualOldFramePathEntrySmooth432 U _ _ i j
    change ContDiff ℝ ⊤ ((fun az:E=>actualFramePathMatrix U az.1 (endSigned rL (canonicalRoute (actualFirstVariableOffset L J d))) (List.replicate L (.inl axis)) i j) ∘ (fun az:F=>(az.1,az.2.1)))
    exact hh.comp hL
  have hG:∀i j,ContDiff ℝ ⊤ (fun az:F=>G0 az i j):=by
    intro i j
    have hh:ContDiff ℝ ⊤ (fun az:E=>actualFirstProtectedRootFrameInverse432 U rR lift σR az.1 az.2 r0 (member d) i j):=
      actualOldProtectedRootInverseEntrySmooth432 U rR lift σR r0 (member d) i j
    change ContDiff ℝ ⊤ ((fun az:E=>actualFirstProtectedRootFrameInverse432 U rR lift σR az.1 az.2 r0 (member d) i j) ∘ (fun az:F=>(az.1,az.2.2)))
    exact hh.comp hR
  exact actualOldMatrixEntryProductSmooth432 (fun az=>F0 az*P0 az) G0
    (actualOldMatrixEntryProductSmooth432 F0 P0 hF hP) hG i j

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldProtectedConnectorSampleEntrySmooth432
