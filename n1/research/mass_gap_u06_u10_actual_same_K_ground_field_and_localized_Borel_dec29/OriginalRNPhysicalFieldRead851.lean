import XuGap.OriginalRNPhysicalHeatBinding851
import XuGap.OriginalU06RNAllSchwartzRead851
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
local notation "N" => originalRNPhysicalHeatBinding851 L B M C hRead
local notation "hOld" => originalRNPhysicalCutReadOld851 L S C.spectrum (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R hRead
theorem originalRNPhysicalHeightRead851 (i:ι) (n:ℕ):
    OriginalRNReadEq851 (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R ((M i).matrix (originalU06Height851 n))
      ((N i).matrix (originalU06Height851 n)):=by
  have h:0<(1/(1+(n:ℚ))) :=by positivity
  have he:((1/(1+(n:ℚ)):ℚ):ℝ)=originalU06Height851 n:=by
    push_cast
    rfl
  simpa only [he] using originalRNPhysicalHeatBinding_read851 L B M C hRead i _ h

theorem originalRNPhysicalFieldRead851 (i:ι) (f:SpaceTest) (k:ℕ):
    OriginalRNReadEq851 (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R ((originalU06RNFullRegister851 (M i) f).cols k)
      ((originalU06RNFullRegister851 (N i) f).cols k):=
  originalU06RNColumnSchwartzRead851 (M i) (N i) (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R C.cont.continuous
    C.mulClosed C.mulLaw C.addClosed C.smulClosed C.addLaw C.smulLaw C.cost
    (originalRNPhysicalReadWave851 L S C.spectrum (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R hOld)
    (originalRNPhysicalReadInverse851 L S C.spectrum (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R hOld)
    (originalRNPhysicalHeightRead851 L B M C hRead i)
    (originalRNPhysicalReadBand851 L S C.spectrum (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R hOld) f k
#print axioms originalRNPhysicalHeightRead851
#print axioms originalRNPhysicalFieldRead851
end
end XuGap.NativeSchwartz
