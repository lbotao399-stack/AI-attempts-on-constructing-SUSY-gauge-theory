import Step05ActualFirstDeterminantPhysicalAllLabelsColorSign432

/-! Actual symmetric used covariance defect from the SAME original
one-sided own-window residual. No claim Rtilde symmetric; exact
algebra with actual full selected positive A inverse. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators Matrix
variable {G:Type}[Fintype G][DecidableEq G]

theorem actualFirstOwnWindowDifference432 (A:Matrix G G ℝ)
    (hA:IsUnit A.det)(O:NativeWindowRoster G):
    actualRtilde A O 0-A⁻¹=A⁻¹*actualDefect A O 0:=by
  have hInv:A⁻¹*A=1:=Matrix.nonsing_inv_mul A hA
  unfold actualDefect
  simp only [zero_smul,add_zero]
  noncomm_ring [hInv]

theorem actualFirstOwnWindowTransposeDifference432 (A:Matrix G G ℝ)
    (hA:IsUnit A.det)(hInvT:(A⁻¹)ᵀ=A⁻¹)(O:NativeWindowRoster G):
    (actualRtilde A O 0)ᵀ-A⁻¹=(actualDefect A O 0)ᵀ*A⁻¹:=by
  have h:=congrArg Matrix.transpose (actualFirstOwnWindowDifference432 A hA O)
  simpa only [Matrix.transpose_sub,Matrix.transpose_mul,hInvT] using h

theorem actualFirstSymCovarianceDefectFromOneSided432 (A:Matrix G G ℝ)
    (hA:IsUnit A.det)(hInvT:(A⁻¹)ᵀ=A⁻¹)(O:NativeWindowRoster G):
    A*actualSymCovariance A O-1=
      (1/2:ℝ) • (actualDefect A O 0+
        A*(actualDefect A O 0)ᵀ*A⁻¹):=by
  let E:=actualDefect A O 0
  let R:=actualRtilde A O 0
  have hInv:A*A⁻¹=1:=Matrix.mul_nonsing_inv A hA
  have he:E=A*R-1:=by simp [E,R,actualDefect]
  have hRt:Rᵀ-A⁻¹=Eᵀ*A⁻¹:=actualFirstOwnWindowTransposeDifference432 A hA hInvT O
  have hRt' : Rᵀ=Eᵀ*A⁻¹+A⁻¹:=by exact sub_eq_iff_eq_add.mp hRt
  unfold actualSymCovariance
  change A*((1/2:ℝ) • (R+Rᵀ))-1=(1/2:ℝ) • (E+A*Eᵀ*A⁻¹)
  rw [hRt',Matrix.mul_smul,Matrix.mul_add,Matrix.mul_add,←Matrix.mul_assoc A Eᵀ A⁻¹,hInv]
  have hAR:A*R=E+1:=by exact (sub_eq_iff_eq_add.mp he.symm)
  rw [hAR]
  module

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstSymCovarianceDefectFromOneSided432
