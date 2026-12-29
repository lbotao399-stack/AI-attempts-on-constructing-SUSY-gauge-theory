import XuGap.OriginalRNPhysicalHeatRoster851
import XuGap.OriginalU06RNActualRationalHeat851
import XuGap.OriginalRNPhysicalCutRead851
import XuGap.ActualCommonRNSpectralClosureData
namespace XuGap.NativeSchwartz
noncomputable section
open Set
open scoped CompactlySupported
variable {H K ι I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 [Encodable ι] [Encodable I] (L:I→Momentum→Momentum) {S:JointSpectrum H}
 (B:ℕ→H→L[ℂ]H) (M:ι→OriginalU06HeatFamily851 S)
variable {v:ℕ→K} {r:ℕ→ℕ→ℕ} (C:ActualRNClosureSpectrum S (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) v r
 (actualCompleteSpectralReal_mem S (originalRNPhysicalHeatSeed851 L B M)))
 (hRead:∀ n,OriginalRNReadEq851 (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R (S.read (originalRNPhysicalCutFamily851 L n))
    (C.spectrum.read (originalRNPhysicalCutFamily851 L n)))

def originalRNPhysicalHeatBinding851 (i:ι):OriginalU06HeatFamily851 C.spectrum:=
  originalU06RNActualHeat851 C.spectrum (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R C.mulClosed C.mulLaw C.smulClosed C.smulLaw C.cost (M i)
    (originalRNPhysicalHeatSeed_mem851 L B M i)
    (originalRNPhysicalReadHeat851 L S C.spectrum (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R
      (originalRNPhysicalCutReadOld851 L S C.spectrum (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R hRead))
theorem originalRNPhysicalHeatBinding_read851 (i:ι) (t:ℚ) (ht:0<t):
    OriginalRNReadEq851 (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R ((M i).matrix t)
      ((originalRNPhysicalHeatBinding851 L B M C hRead i).matrix t):=
  originalU06RNActualHeatRead851 C.spectrum (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R C.mulClosed C.mulLaw C.smulClosed C.smulLaw C.cost (M i)
    (originalRNPhysicalHeatSeed_mem851 L B M i)
    (originalRNPhysicalReadHeat851 L S C.spectrum (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R
      (originalRNPhysicalCutReadOld851 L S C.spectrum (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R hRead)) t ht
#print axioms originalRNPhysicalHeatBinding851
#print axioms originalRNPhysicalHeatBinding_read851
end
end XuGap.NativeSchwartz
