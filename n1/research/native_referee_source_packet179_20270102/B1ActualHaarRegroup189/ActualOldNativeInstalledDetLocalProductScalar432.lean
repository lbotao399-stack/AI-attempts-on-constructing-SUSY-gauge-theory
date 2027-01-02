import ActualOldNativeInstalledDetLocalLog432
import ActualOldNativeRealExpNegCompleteProduct432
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
local instance b1DetInstalledSubNW9442:NeZero N.val:=⟨N.ne_zero⟩
local instance b1DetInstalledSubMW9442:NeZero M.val:=⟨M.ne_zero⟩
local instance b1DetInstalledSubMetricW9442:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>Link N.val×Fin 3
variable {Seed R:Type}[Fintype Seed][Fintype R]
theorem actualOldNativeInstalledDetLocalProductScalar432(L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (A:Rows Col R)(Aflat:Matrix Col Col ℝ):
    (∏e:Link N.val,Complex.exp (actualOldNativeInstalledDetLocalExponent432 L sites r tree A Aflat e))=
      Complex.exp (-((∑e:Link N.val,actualOldNativeDetLocalPairNegativeLog432 L r
        (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) Aflat e:ℝ):ℂ)):=by
  exact actualOldNativeRealExpNegCompleteProduct432 (fun e:Link N.val=>actualOldNativeDetLocalPairNegativeLog432 L r
    (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) Aflat e)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInstalledDetLocalProductScalar432
