import XuGap.OriginalRNPhysicalChargeSeed851
import XuGap.OriginalRNPhysicalGroupSeed851
import XuGap.OriginalRNPhysicalOldCode851
namespace XuGap.NativeSchwartz
noncomputable section
open Set
variable {H ι J I L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Encodable J] [Encodable I] [Group L] [TopologicalSpace L]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
 (hGen:IsTranslationGenerator S 0 (F.susy.P 0))
 (M:ι→OriginalU06HeatFamily851 S) (b:J→ι)
 (P0:ActualOriginalPoincareFiber (L:=L) S) (g:I→L)
 (B:ℕ→H→L[ℂ]H) (A:ℕ→H→L[ℂ]H)
local notation "Bc" => originalRNPhysicalChargeSeed851 hGen B
local notation "Bg" => originalRNGroupSeed851 Bc P0.W g A
local notation "M0" => (M ∘ b)
local notation "Lpos" => (fun i:I=>P0.P (g i))
local notation "D" => actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 Lpos Bg M0)
def originalRNPhysicalAllChargeCode851 (e:Bool)(i:Fin 2)(k:ℕ):ℕ:=
  originalRNGroupCompleteCode851 (ι:=J) (.inl (Encodable.encode (.inr (e,i,k):ℕ⊕(Bool×Fin 2×ℕ))):OriginalRNGroupIndex851 I)
theorem originalRNPhysicalAllChargeRead851 (e:Bool)(i:Fin 2)(k:ℕ):
    D (originalRNPhysicalAllChargeCode851 (J:=J) (I:=I) e i k)=originalRNPhysicalChargeCol851 S F.susy hGen.cutoff e i k:=by
  unfold originalRNPhysicalAllChargeCode851
  rw [originalRNGroupCompleteRead851]
  change originalRNPhysicalChargeSeed851 hGen B _=_
  rw [originalRNPhysicalChargeSeed_read851]
  rfl
theorem originalRNPhysicalAllChargeMem851 (e:Bool)(i:Fin 2)(k:ℕ):
    originalRNPhysicalChargeCol851 S F.susy hGen.cutoff e i k∈closure (range D):=
  subset_closure ⟨originalRNPhysicalAllChargeCode851 (J:=J) (I:=I) e i k,
    originalRNPhysicalAllChargeRead851 F hGen M b P0 g B A e i k⟩

def originalRNPhysicalAllOldIndex851 (I:Type) [Encodable I] (n:ℕ):ℕ:=
  Encodable.encode (.inl (Encodable.encode (.inl n:ℕ⊕(Bool×Fin 2×ℕ))):OriginalRNGroupIndex851 I)
theorem originalRNPhysicalAllOldRead851 (n:ℕ):
    Bg (originalRNPhysicalAllOldIndex851 I n)=B n:=by
  unfold originalRNPhysicalAllOldIndex851
  rw [originalRNGroupSeed_code851]
  change originalRNPhysicalChargeSeed851 hGen B _=_
  rw [originalRNPhysicalChargeSeed_read851]
  rfl
#print axioms originalRNPhysicalAllChargeRead851
#print axioms originalRNPhysicalAllChargeMem851
#print axioms originalRNPhysicalAllOldRead851
end
end XuGap.NativeSchwartz
