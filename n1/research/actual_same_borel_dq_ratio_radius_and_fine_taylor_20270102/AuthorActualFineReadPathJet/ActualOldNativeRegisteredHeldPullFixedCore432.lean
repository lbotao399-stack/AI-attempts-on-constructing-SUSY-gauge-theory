import ActualOldRegisteredOrdinaryInputCoreUnified432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualSixPhysicalRows851
open scoped Matrix Matrix.Norms.L2Operator
open Set
set_option maxHeartbeats 1000000
noncomputable section

variable {n m:ℕ}[NeZero n][NeZero m]

/-- Literal original registered M and coarse carry are unchanged when
only raw fine U and raw predictor Q vary at fixed copied Ubar,W. -/
theorem actualOldNativeRegisteredHeldPullFixed432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (v:ActualPhysicalRowScalars)(U U0 Ubar:Config n)(W:Config m)(Q Q0:Config m)(R:ℕ)
    (b:InputRow (RegisteredFace n) (RegisteredBond m)):
    pull (registeredOrdinaryInput S step row v U Ubar W Q R).eval b=
      pull (registeredOrdinaryInput S step row v U0 Ubar W Q0 R).eval b:=by
  simp only [pull,carry,Input.eval,physicalRows,registeredOrdinaryInput]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredHeldPullFixed432
