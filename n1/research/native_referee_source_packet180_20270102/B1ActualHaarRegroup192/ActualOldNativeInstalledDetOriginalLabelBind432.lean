import ActualOldNativeRealExpNegCompleteProduct432
import ActualOldNativeInstalledDetLiteralRosterDiagonal432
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
local instance b1DetOriginalRosterNW9442:NeZero N.val:=⟨N.ne_zero⟩
local instance b1DetOriginalRosterMW9442:NeZero M.val:=⟨M.ne_zero⟩
local instance b1DetOriginalRosterMetricW9442:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>Link N.val×Fin 3
theorem actualOldNativeInstalledDetDiagonalBind432(L:ℕ)(r:ℝ)(A:Matrix Col Col ℝ)(u:ℝ)(q:Col):
    actualOldNativeDetWindowResolventDiag432 L r A u q=
      actualRtilde A (actualOldReversePhysicalAllWindows432 (N:=N) L r) u q q:=by
  rw [←actualOldNativeInstalledDetLiteralRosterEq432]
  exact actualOldNativeInstalledDetLiteralRosterDiagonal432 L r A u q
theorem actualOldNativeInstalledDetLocalPairRealBind432(L:ℕ)(r:ℝ)(G Aflat:Matrix Col Col ℝ)(e:Link N.val):
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
    actualOldNativeDetLocalPairNegativeLog432 L r G Aflat e=
      actualFirstPhysicalDeterminantNegativeLog432 G Aflat O O (.localPair e):=by
  intro O
  unfold actualOldNativeDetLocalPairNegativeLog432 actualFirstPhysicalDeterminantNegativeLog432 actualFirstWindowPairedLocalLog432
  simp_rw [actualOldNativeInstalledDetDiagonalBind432]
  rfl

theorem actualOldNativeInstalledDetLocalSumRealBind432(L:ℕ)(r:ℝ)(G Aflat:Matrix Col Col ℝ):
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
    (∑e:Link N.val,actualOldNativeDetLocalPairNegativeLog432 L r G Aflat e)=
      ∑e:Link N.val,actualFirstPhysicalDeterminantNegativeLog432 G Aflat O O (.localPair e):=by
  intro O
  apply Finset.sum_congr rfl
  intro e _
  exact actualOldNativeInstalledDetLocalPairRealBind432 L r G Aflat e
variable {Seed R:Type}[Fintype Seed][Fintype R]
theorem actualOldNativeInstalledDetOriginalLabelBind432
    (L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (A:Rows Col R)(Aflat:Matrix Col Col ℝ)(e:Link N.val):
    let G:=fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
    actualOldNativeInstalledDetLocalExponent432 L sites r tree A Aflat e=
      -(actualFirstPhysicalDeterminantNegativeLog432 G Aflat O O (.localPair e):ℂ):=by
  intro G O
  unfold actualOldNativeInstalledDetLocalExponent432
  exact congrArg (fun x:ℝ=>-(x:ℂ)) (actualOldNativeInstalledDetLocalPairRealBind432 L r G Aflat e)
theorem actualOldNativeInstalledDetOriginalLocalProduct432
    (L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (A:Rows Col R)(Aflat:Matrix Col Col ℝ):
    let G:=fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
    (∏e:Link N.val,Complex.exp (actualOldNativeInstalledDetLocalExponent432 L sites r tree A Aflat e))=
      Complex.exp (-((∑e:Link N.val,actualFirstPhysicalDeterminantNegativeLog432 G Aflat O O (.localPair e):ℝ):ℂ)):=by
  intro G O
  simp_rw [actualOldNativeInstalledDetOriginalLabelBind432 L sites r tree A Aflat]
  exact actualOldNativeRealExpNegCompleteProduct432 (fun e:Link N.val=>actualFirstPhysicalDeterminantNegativeLog432 G Aflat O O (.localPair e))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInstalledDetDiagonalBind432
#print axioms Step17Source.Occupied.Marked.actualOldNativeInstalledDetOriginalLabelBind432
#print axioms Step17Source.Occupied.Marked.actualOldNativeInstalledDetOriginalLocalProduct432


#print axioms Step17Source.Occupied.Marked.actualOldNativeInstalledDetLocalPairRealBind432
#print axioms Step17Source.Occupied.Marked.actualOldNativeInstalledDetLocalSumRealBind432
