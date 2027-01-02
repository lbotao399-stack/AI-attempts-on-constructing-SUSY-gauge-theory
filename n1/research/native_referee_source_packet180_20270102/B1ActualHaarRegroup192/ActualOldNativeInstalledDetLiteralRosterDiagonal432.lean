import ActualOldNativeInstalledDetLiteralRosterEq432
import ActualOldNativeInverseDiagInstanceIrrel432
import ActualOldNativeDetGenericOwnDiagonal432
import ActualOldNativeWindowDeterminantNumericalRole432
import ActualOldReversePhysicalAllWindowsUnified432
/-! Exact same original midpoint principal inverse diagonal in the
installed owner local determinant exponent and the original signed
physical determinant label. The entire product of installed detLog
is exp(−sum localPair F), not a second log determinant. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix MeasureTheory Set XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualPrincipalGramSpectral851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance b1DetLocalRosterNW9442:NeZero N.val:=⟨N.ne_zero⟩
local instance b1DetLocalRosterMW9442:NeZero M.val:=⟨M.ne_zero⟩
local instance b1DetLocalRosterMetricW9442:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>Link N.val×Fin 3
theorem actualOldNativeInstalledDetLiteralRosterDiagonal432(L:ℕ)(r:ℝ)(A:Matrix Col Col ℝ)(u:ℝ)(q:Col):
    actualOldNativeDetWindowResolventDiag432 L r A u q=
      actualRtilde A (actualOldNativeInstalledDetLiteralRoster432 (N:=N) L r) u q q:=by
  classical
  rw [actualOldNativeDetGenericOwnDiagonal432]
  unfold actualOldNativeDetWindowResolventDiag432 actualOldNativeInstalledDetLiteralRoster432
  exact actualOldNativeInverseDiagInstanceIrrel432 _ _ _ _ _ _
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInstalledDetLiteralRosterDiagonal432
