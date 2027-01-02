import ActualFirstProtectedRootFrameMatrixCore432

/-! Exact original declaration subsection from ActualOldProtectedConnectorMeanGauge432, coimport-safe with literal raw compact graph. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativePathEdit948
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstProtectedConnectorMean432
    (Ubar:Config n)(rootL rootR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)
    (a:ActualFrameInput n)(zL zR:FrameVec I)(r0:I)
    (L J:ℕ)(axis:Fin 4)(member:ActualFirstVariableOffsetChoice L J→I):Mat2:=
  (1/(L:ℂ)^(4*J)) •
    ∑ d:ActualFirstVariableOffsetChoice L J,
      actualFirstProtectedRootFrameMatrix432 Ubar rootL lift σL a zL r0 (member d)*
      actualFramePathMatrix Ubar a
        (endSigned rootL (canonicalRoute (actualFirstVariableOffset L J d)))
        (List.replicate L (.inl axis))*
      actualFirstProtectedRootFrameInverse432 Ubar rootR lift σR a zR r0 (member d)


end
end Step17Source.Occupied.HardTwo
