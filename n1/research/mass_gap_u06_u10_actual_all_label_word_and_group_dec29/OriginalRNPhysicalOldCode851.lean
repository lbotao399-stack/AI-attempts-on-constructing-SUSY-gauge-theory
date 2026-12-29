import XuGap.OriginalRNPhysicalHeatRoster851
namespace XuGap.NativeSchwartz
noncomputable section
open Set
variable {H ι I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Encodable ι] [Encodable I] (L:I→Momentum→Momentum) {S:JointSpectrum H}
  (B:ℕ→H→L[ℂ]H) (M:ι→OriginalU06HeatFamily851 S)
def originalRNPhysicalOldCode851 (ι I:Type) [Encodable ι] [Encodable I] (n:ℕ):ℕ:=
  actualCompleteSpectralOldCode
    (Encodable.encode (.inl (originalU06SeedCode851 (.inl n:OriginalU06HeatSeedIndex851 ι)):ℕ⊕OriginalRNPhysicalCutIndex851 I))
theorem originalRNPhysicalOldRead851 (n:ℕ):
    actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M) (originalRNPhysicalOldCode851 ι I n)=B n:=by
  unfold originalRNPhysicalOldCode851
  rw [actualCompleteSpectralOld_read]
  change originalRNPhysicalCutSeed851 L S (originalU06AlgebraSeed851 B M) _=_
  rw [originalRNPhysicalCutSeedOld851,originalU06Seed_old851]
#print axioms originalRNPhysicalOldRead851
end
end XuGap.NativeSchwartz
