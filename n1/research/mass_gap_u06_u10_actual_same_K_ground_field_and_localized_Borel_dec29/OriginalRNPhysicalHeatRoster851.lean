import XuGap.OriginalRNPhysicalCutRoster851
import XuGap.ActualCommonRNSpectralCompleteSeed
import XuGap.OriginalU06ActualHeatSeedRoster851
namespace XuGap.NativeSchwartz
noncomputable section
open Set
variable {H ι I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Encodable ι] [Encodable I] (L:I→Momentum→Momentum) {S:JointSpectrum H}
 (B:ℕ→H→L[ℂ]H) (M:ι→OriginalU06HeatFamily851 S)
def originalRNPhysicalHeatSeed851:=originalRNPhysicalCutSeed851 L S (originalU06AlgebraSeed851 B M)
theorem originalRNPhysicalHeatSeed_mem851 (i:ι) (r:ℚ) (hr:0<r):
    (M i).matrix r∈closure (range (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M))) :=by
  let n:=originalU06SeedCode851 (.inr (.inl (i,r)))
  let k:=Encodable.encode (.inl n:ℕ⊕OriginalRNPhysicalCutIndex851 I)
  apply subset_closure
  refine ⟨actualCompleteSpectralOldCode k,?_⟩
  rw [actualCompleteSpectralOld_read]
  change originalRNPhysicalCutSeed851 L S (originalU06AlgebraSeed851 B M) k=(M i).matrix r
  rw [originalRNPhysicalCutSeedOld851]
  exact originalU06Seed_matrix851 B M i r hr
theorem originalRNPhysicalHeatSeed_old851 (n:ℕ):
    B n∈closure (range (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M))) :=by
  let j:=originalU06SeedCode851 (.inl n:OriginalU06HeatSeedIndex851 ι)
  let k:=Encodable.encode (.inl j:ℕ⊕OriginalRNPhysicalCutIndex851 I)
  apply subset_closure
  refine ⟨actualCompleteSpectralOldCode k,?_⟩
  rw [actualCompleteSpectralOld_read]
  change originalRNPhysicalCutSeed851 L S (originalU06AlgebraSeed851 B M) k=B n
  rw [originalRNPhysicalCutSeedOld851]
  exact originalU06Seed_old851 B M n
#print axioms originalRNPhysicalHeatSeed_mem851
#print axioms originalRNPhysicalHeatSeed_old851
end
end XuGap.NativeSchwartz
