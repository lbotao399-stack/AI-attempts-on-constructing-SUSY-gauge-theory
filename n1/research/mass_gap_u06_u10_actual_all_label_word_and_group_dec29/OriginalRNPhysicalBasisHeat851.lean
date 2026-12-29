import XuGap.OriginalRNPhysicalHeatBinding851
import XuGap.OriginalRNPhysicalFieldRead851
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
 (hLin:∀ i (t:ℚ),0<t→∃ A:Finset J,∃ c:J→ℂ,
    (M i).matrix t=∑ j∈A,c j•(M (b j)).matrix t)
local notation "D0" => actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))
local notation "hOld" => originalRNPhysicalCutReadOld851 L S C.spectrum D0 C.R hRead
include C hLin in
theorem originalRNPhysicalBasisHeat_mem851 (i:ι) (t:ℚ) (ht:0<t):
    (M i).matrix t∈closure (range D0):=by
  obtain ⟨A,c,he⟩:=hLin i t ht
  rw [he]
  clear he
  classical
  have hz: (0:H→L[ℂ]H)∈closure (range D0):=by
    have hh:=C.smulClosed 0 ⟨D0 0,subset_closure (mem_range_self _)⟩
    simpa using hh
  have hm (j:J):c j•(M (b j)).matrix t∈closure (range D0):=
    C.smulClosed (c j) ⟨(M (b j)).matrix t,originalRNPhysicalHeatSeed_mem851 L B (M ∘ b) j t ht⟩
  induction A using Finset.induction_on with
  | empty=>simpa using hz
  | insert a s ha hs=>
    rw [Finset.sum_insert ha]
    exact C.addClosed ⟨_,hm a⟩ ⟨_,hs⟩

def originalRNPhysicalBasisHeat851 (i:ι):OriginalU06HeatFamily851 C.spectrum:=
  originalU06RNActualHeat851 C.spectrum D0 C.R C.mulClosed C.mulLaw C.smulClosed C.smulLaw C.cost (M i)
    (originalRNPhysicalBasisHeat_mem851 L B M b C hLin i)
    (originalRNPhysicalReadHeat851 L S C.spectrum D0 C.R hOld)
theorem originalRNPhysicalBasisHeat_read851 (i:ι) (t:ℚ) (ht:0<t):
    OriginalRNReadEq851 D0 C.R ((M i).matrix t)
      ((originalRNPhysicalBasisHeat851 L B M b C hRead hLin i).matrix t):=
  originalU06RNActualHeatRead851 C.spectrum D0 C.R C.mulClosed C.mulLaw C.smulClosed C.smulLaw C.cost (M i)
    (originalRNPhysicalBasisHeat_mem851 L B M b C hLin i)
    (originalRNPhysicalReadHeat851 L S C.spectrum D0 C.R hOld) t ht
#print axioms originalRNPhysicalBasisHeat_mem851
#print axioms originalRNPhysicalBasisHeat851
#print axioms originalRNPhysicalBasisHeat_read851
end
end XuGap.NativeSchwartz
