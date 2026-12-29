import XuGap.OriginalRNPhysicalContinuum851
import XuGap.OriginalU06PhysicalHeatAdjointSource851
import XuGap.OriginalU06RNSelectedTranslation851
namespace XuGap.NativeSchwartz
noncomputable section
open Set
open scoped CompactlySupported
variable {H K ι I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 [Encodable ι] [Encodable I] (L:I→Momentum→Momentum) {S:JointSpectrum H}
 (B:ℕ→H→L[ℂ]H) (M:ι→OriginalU06HeatFamily851 S)
variable {v:ℕ→K} {r:ℕ→ℕ→ℕ}
 (C:ActualRNClosureSpectrum S (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) v r
 (actualCompleteSpectralReal_mem S (originalRNPhysicalHeatSeed851 L B M)))
 (hRead:∀ n,OriginalRNReadEq851 (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R (S.read (originalRNPhysicalCutFamily851 L n))
    (C.spectrum.read (originalRNPhysicalCutFamily851 L n)))
 (F:ContinuumFields S.resolution ι)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
def originalRNPhysicalActualContinuum851:ActualRNContinuumRegister (R:=C.spectrum.resolution) ι:=
  originalRNPhysicalContinuum851 L B M C hRead F hM
    (fun i t ht=>originalU06PhysicalHeatAdjoint851 F M hM i t (by exact_mod_cast ht))
theorem originalRNPhysicalActualTranslation851 (i:ι) (f:SpaceTest) (x:Momentum) (k:ℕ):
    C.spectrum.move x*((originalRNPhysicalActualContinuum851 L B M C hRead F hM).forward i f).cols k=
      ((originalRNPhysicalActualContinuum851 L B M C hRead F hM).forward i (actualTestShift x f)).cols k*C.spectrum.move x:=
  originalU06RNSelectedTranslation851 (originalRNPhysicalHeatBinding851 L B M C hRead i) f x k
#print axioms originalRNPhysicalActualContinuum851
#print axioms originalRNPhysicalActualTranslation851
end
end XuGap.NativeSchwartz
