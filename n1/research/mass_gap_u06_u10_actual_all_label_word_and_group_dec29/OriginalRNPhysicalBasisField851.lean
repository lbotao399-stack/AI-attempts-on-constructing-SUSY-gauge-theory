import XuGap.OriginalRNPhysicalBasisHeat851
import XuGap.OriginalU06RNAllSchwartzRead851
import XuGap.OriginalU06PhysicalBasisLinear851
namespace XuGap.NativeSchwartz
noncomputable section
open Set
open scoped CompactlySupported BigOperators
variable {H K ι J I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 [Encodable J] [Encodable I] (L:I→Momentum→Momentum) {S:JointSpectrum H}
 (B:ℕ→H→L[ℂ]H) (M:ι→OriginalU06HeatFamily851 S) (b:J→ι)
variable {v:ℕ→K} {r:ℕ→ℕ→ℕ}
 (C:ActualRNClosureSpectrum S (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))) v r
 (actualCompleteSpectralReal_mem S (originalRNPhysicalHeatSeed851 L B (M ∘ b))))
 (hRead:∀ n,OriginalRNReadEq851 (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))) C.R
    (S.read (originalRNPhysicalCutFamily851 L n)) (C.spectrum.read (originalRNPhysicalCutFamily851 L n)))
 (F:ContinuumFields S.resolution ι)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hLin:∀ i,∃ A:Finset J,∃ c:J→ℂ,∀ u v:S.resolution.smooth,
    (F.form i).read 0 u v=∑ j∈A,c j*(F.form (b j)).read 0 u v)
local notation "D0" => actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))
local notation "hOld" => originalRNPhysicalCutReadOld851 L S C.spectrum D0 C.R hRead
def originalRNPhysicalBasisActualHeat851 (i:ι):OriginalU06HeatFamily851 C.spectrum:=
  originalRNPhysicalBasisHeat851 L B M b C hRead
    (fun i t ht=>originalU06PhysicalBasisLinear851 F M b hM hLin i t (by exact_mod_cast ht)) i
local notation "N" => originalRNPhysicalBasisActualHeat851 L B M b C hRead F hM hLin
theorem originalRNPhysicalBasisHeightRead851 (i:ι) (n:ℕ):
    OriginalRNReadEq851 D0 C.R ((M i).matrix (originalU06Height851 n))
      ((N i).matrix (originalU06Height851 n)):=by
  have h:0<(1/(1+(n:ℚ))) :=by positivity
  have he:((1/(1+(n:ℚ)):ℚ):ℝ)=originalU06Height851 n:=by
    push_cast
    rfl
  simpa only [he] using originalRNPhysicalBasisHeat_read851 L B M b C hRead
    (fun i t ht=>originalU06PhysicalBasisLinear851 F M b hM hLin i t (by exact_mod_cast ht)) i _ h

theorem originalRNPhysicalBasisFieldRead851 (i:ι) (f:SpaceTest) (k:ℕ):
    OriginalRNReadEq851 D0 C.R ((originalU06RNFullRegister851 (M i) f).cols k)
      ((originalU06RNFullRegister851 (N i) f).cols k):=
  originalU06RNColumnSchwartzRead851 (M i) (N i) D0 C.R C.cont.continuous
    C.mulClosed C.mulLaw C.addClosed C.smulClosed C.addLaw C.smulLaw C.cost
    (originalRNPhysicalReadWave851 L S C.spectrum D0 C.R hOld)
    (originalRNPhysicalReadInverse851 L S C.spectrum D0 C.R hOld)
    (originalRNPhysicalBasisHeightRead851 L B M b C hRead F hM hLin i)
    (originalRNPhysicalReadBand851 L S C.spectrum D0 C.R hOld) f k
#print axioms originalRNPhysicalBasisActualHeat851
#print axioms originalRNPhysicalBasisHeightRead851
#print axioms originalRNPhysicalBasisFieldRead851
end
end XuGap.NativeSchwartz
