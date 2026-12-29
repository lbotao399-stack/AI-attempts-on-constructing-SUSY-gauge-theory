import XuGap.OriginalReadingFramePhase944

/-! The literal changed Fock bra/graph top wedge scalars cancel.
Original SlaterDet supplies the exact wedge change for each frame,
and the same ordered word is complex linear on the Fock carrier. -/
namespace XuGap
open Matrix
open scoped ComplexConjugate InnerProductSpace
noncomputable section
variable {I H:Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem originalReadingMarkedPhaseCancel944 (A B D Dp:Matrix I I ℂ)
    (h:B*Dp=D*A)
    (hA:‖A.det‖=1) (hB:‖B.det‖=1)
    (hD:D.det=(‖D.det‖:ℂ)) (hDp:Dp.det=(‖Dp.det‖:ℂ))
    (hNZ:D.det≠0) (T:H→ₗ[ℂ]H) (u v:H):
    ⟪B.det • u,T (A.det • v)⟫_ℂ=⟪u,T v⟫_ℂ := by
  rw [map_smul,inner_smul_left,inner_smul_right]
  rw [←mul_assoc,originalReadingFramePhase944 A B D Dp h hA hB hD hDp hNZ,one_mul]

theorem originalMissingMarkedPhaseCancel944 (A:Matrix I I ℂ)
    (hA:‖A.det‖=1) (hSign:A.det=(‖A.det‖:ℂ))
    (T:H→ₗ[ℂ]H) (u v:H):
    ⟪A.det • u,T v⟫_ℂ=⟪u,T v⟫_ℂ := by
  rw [originalMissingFrameDet944 A hA hSign,one_smul]

#print axioms originalReadingMarkedPhaseCancel944
#print axioms originalMissingMarkedPhaseCancel944
end
end XuGap
