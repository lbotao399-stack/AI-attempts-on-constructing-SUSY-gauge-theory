import ActualOldAmbientProtectedSampleSmooth432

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

local notation "G"=>ActualOldFrameAmbient432 n
local notation "F"=>G×(ActualFrameInput n×(FrameVec I×FrameVec I))
variable {L J:ℕ}
def actualOldAmbientProtectedConnectorMean432
    (Ubar:G)(rootL rootR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)
    (a:ActualFrameInput n)(zL zR:FrameVec I)(r0:I)
    (L J:ℕ)(axis:Fin 4)(member:ActualFirstVariableOffsetChoice L J→I):Mat2:=
  (1/(L:ℂ)^(4*J)) •
    ∑ d:ActualFirstVariableOffsetChoice L J,
      actualOldAmbientProtectedRootFrame432 Ubar rootL lift σL a zL r0 (member d)*
      actualOldAmbientPathMatrix432 Ubar a
        (endSigned rootL (canonicalRoute (actualFirstVariableOffset L J d)))
        (List.replicate L (.inl axis))*
      actualOldAmbientProtectedRootInverse432 Ubar rootR lift σR a zR r0 (member d)

theorem actualOldAmbientProtectedConnectorMeanEntrySmooth432
    (rL rR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)(r0:I)(axis:Fin 4)
    (member:ActualFirstVariableOffsetChoice L J→I)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun az:F=>actualOldAmbientProtectedConnectorMean432 az.1 rL rR lift σL σR
       az.2.1 az.2.2.1 az.2.2.2 r0 L J axis member i j):=by
  unfold actualOldAmbientProtectedConnectorMean432
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro d _
  exact actualOldAmbientProtectedConnectorSampleEntrySmooth432 rL rR lift σL σR r0 axis member d i j

theorem actualOldAmbientProtectedConnectorMeanPhysical432(U:Config n)(rL rR:Site n)
    (lift:I→LiftVector)(σL σR:FrameOrder)(a:ActualFrameInput n)(zL zR:FrameVec I)
    (r0:I)(axis:Fin 4)(member:ActualFirstVariableOffsetChoice L J→I):
    actualOldAmbientProtectedConnectorMean432 (actualOldFrameAmbientPhysical432 U) rL rR lift σL σR a zL zR r0 L J axis member=
    actualFirstProtectedConnectorMean432 U rL rR lift σL σR a zL zR r0 L J axis member:=by
  simp only [actualOldAmbientProtectedConnectorMean432,actualFirstProtectedConnectorMean432,
    actualOldAmbientProtectedRootFrame432,actualFirstProtectedRootFrameMatrix432,
    actualOldAmbientProtectedRootInverse432,actualFirstProtectedRootFrameInverse432,
    actualOldAmbientPathPhysical432]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientProtectedConnectorMeanEntrySmooth432

#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientProtectedConnectorMeanPhysical432
