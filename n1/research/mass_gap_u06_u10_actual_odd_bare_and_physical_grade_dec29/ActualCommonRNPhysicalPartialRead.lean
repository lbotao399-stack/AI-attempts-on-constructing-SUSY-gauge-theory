import XuGap.OriginalRNPhysicalBasisField851
import XuGap.ActualCommonRNPartialColumnRead
namespace XuGap.NativeSchwartz
noncomputable section
open Set Filter Topology
variable {H K ι J I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 [Encodable I] [Encodable J] (L:I→Momentum→Momentum) {S:JointSpectrum H}
 (M:ι→OriginalU06HeatFamily851 S) (b:J→ι) (B:ℕ→H→L[ℂ]H)
 {v:ℕ→K} {r:ℕ→ℕ→ℕ}
 (C:ActualRNClosureSpectrum S (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b)))
  v r (actualCompleteSpectralReal_mem S (originalRNPhysicalHeatSeed851 L B (M ∘ b))))
 (hRead:∀ n,OriginalRNReadEq851 (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))) C.R
    (S.read (originalRNPhysicalCutFamily851 L n)) (C.spectrum.read (originalRNPhysicalCutFamily851 L n)))
 (F:ContinuumFields S.resolution ι)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hLin:∀ i,∃ A:Finset J,∃ c:J→ℂ,∀ u v:S.resolution.smooth,
    (F.form i).read 0 u v=∑ j∈A,c j*(F.form (b j)).read 0 u v)
local notation "D" => actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))
local notation "N" => originalRNPhysicalBasisActualHeat851 L B M b C hRead F hM hLin
include hRead in
theorem actualRNPhysicalPartialRead (i:ι) (f:SpaceTest) (n:ℕ):
    OriginalRNReadEq851 D C.R
      (∑ j∈Finset.range n,(originalU06RNFullRegister851 (M i) f).cols j*S.resolution.band j)
      (∑ j∈Finset.range n,(originalU06RNFullRegister851 (N i) f).cols j*C.spectrum.resolution.band j):=by
  apply actualRNPartialColumnRead D C.R C.addClosed C.smulClosed C.addLaw C.smulLaw
  intro j
  exact originalRNReadEq_mul851 D C.R C.mulClosed C.mulLaw
    (originalRNPhysicalBasisFieldRead851 L B M b C hRead F hM hLin i f j)
    (originalRNPhysicalReadBand851 L S C.spectrum D C.R (originalRNPhysicalCutReadOld851 L S C.spectrum D C.R hRead) j)
#print axioms actualRNPhysicalPartialRead
end
end XuGap.NativeSchwartz
