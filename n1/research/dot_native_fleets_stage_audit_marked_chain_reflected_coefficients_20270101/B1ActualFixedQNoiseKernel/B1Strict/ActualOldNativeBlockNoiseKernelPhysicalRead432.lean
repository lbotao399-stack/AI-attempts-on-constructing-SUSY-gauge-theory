import ActualOldNativeBlockNoiseKernelNormalization432
import OriginalActualPhysicalRowPriceBinding851
/-! Exact same original physical block noise scalar inside the original
raw six-row evaluator, not a synthetic probability kernel. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualSixPhysicalRows851 XuGap.ActualNativeCurvatureChord851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C]
theorem actualOldNativeBlockNoiseKernelPhysicalRead432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))(β:ℝ)(b:B):
    actualOldNativeNoiseKernelBare432 β X.κ (X.Q b) (X.V (X.bond b))=
      Real.exp (-β*noiseBase X.eval b):=by
  change Real.exp (-β*X.κ*(chord (X.V (X.bond b)*(X.Q b)⁻¹))^2/2)=
    Real.exp (-β*(X.κ*(chord (X.V (X.bond b)*(X.Q b)⁻¹))^2/2))
  congr 1
  ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBlockNoiseKernelPhysicalRead432
