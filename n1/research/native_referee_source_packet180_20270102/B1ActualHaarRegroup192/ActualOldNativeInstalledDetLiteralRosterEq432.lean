import ActualOldNativeWindowRosterPatchEq432
import ActualOldNativeInstalledDetLocalLog432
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
local instance b1DetLabelNW9442:NeZero N.val:=⟨N.ne_zero⟩
local instance b1DetLabelMW9442:NeZero M.val:=⟨M.ne_zero⟩
local instance b1DetLabelMetricW9442:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>Link N.val×Fin 3
def actualOldNativeInstalledDetLiteralRoster432(L:ℕ)(r:ℝ):NativeWindowRoster Col where
  patch:=actualOldNativeDetWindowPatch432 L r
  center:=actualOldNativeDetWindowCenter432 L r

theorem actualOldNativeInstalledDetLiteralRosterEq432(L:ℕ)(r:ℝ):
    actualOldNativeInstalledDetLiteralRoster432 (N:=N) L r=actualOldReversePhysicalAllWindows432 (N:=N) L r:=by
  apply actualOldNativeWindowRosterPatchEq432
  intro q
  rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInstalledDetLiteralRosterEq432
