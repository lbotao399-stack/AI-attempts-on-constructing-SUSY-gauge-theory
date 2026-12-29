import XuGap.ActualCommonRNPhysicalBandCode
import XuGap.OriginalRNPhysicalCutRead851
namespace XuGap.NativeSchwartz
noncomputable section
open Set Filter Topology
variable {H K ι I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 [Encodable I] [Encodable ι] (L:I→Momentum→Momentum) {S:JointSpectrum H}
 (M:ι→OriginalU06HeatFamily851 S) (B:ℕ→H→L[ℂ]H)
 {v:ℕ→K} (C:ActualRNClosureSpectrum S (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M))
  v actualRNPrimitiveRoster_step (actualCompleteSpectralReal_mem S (originalRNPhysicalHeatSeed851 L B M)))
 (hRead:∀ n,OriginalRNReadEq851 (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)) C.R
    (S.read (originalRNPhysicalCutFamily851 L n)) (C.spectrum.read (originalRNPhysicalCutFamily851 L n)))
local notation "D" => actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B M)
include hRead in
theorem actualRNPhysicalSelectedBandRosterStep (j i:ℕ):
    C.spectrum.resolution.band j (v i)=v (actualRNPrimitiveRoster_step (actualRNPhysicalBandIndex I j) i):=by
  obtain ⟨hm,hr⟩:=originalRNPhysicalReadBand851 L S C.spectrum D C.R
    (originalRNPhysicalCutReadOld851 L S C.spectrum D C.R hRead) j
  rw [←hr,←C.basis (actualRNPhysicalBandIndex I j) i]
  exact congrArg (fun x:closure (range D)=>C.R x (v i)) (Subtype.ext (actualRNPhysicalBandCode L M B j).symm)
#print axioms actualRNPhysicalSelectedBandRosterStep
end
end XuGap.NativeSchwartz
