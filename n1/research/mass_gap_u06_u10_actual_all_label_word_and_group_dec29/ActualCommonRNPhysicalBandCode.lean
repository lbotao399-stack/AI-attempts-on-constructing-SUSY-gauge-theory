import XuGap.OriginalRNPhysicalGroundCode851
namespace XuGap.NativeSchwartz
noncomputable section
open Set Filter Topology
variable {H ι I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Encodable I] [Encodable ι] (L:I→Momentum→Momentum) {S:JointSpectrum H}
  (M:ι→OriginalU06HeatFamily851 S) (base:ℕ→H) (B:ℕ→H→L[ℂ]H)
local notation "B0" => originalRNPhysicalHeatSeed851 L B M
local notation "D" => actualCompleteSpectralSeed S B0
local notation "w" => actualOriginalSpectralVectorRoster (S:=S) base B0
def actualRNPhysicalBandIndex (I:Type) [Encodable I] (j:ℕ):ℕ:=
  actualCompleteSpectralOldCode (originalRNPhysicalCutSeedCode851
    (.inl (.inr (.inr (.inr (.inl j)))):OriginalRNPhysicalCutIndex851 I))
theorem actualRNPhysicalBandCode (j:ℕ):D (actualRNPhysicalBandIndex I j)=S.resolution.band j:=by
  unfold actualRNPhysicalBandIndex
  rw [actualCompleteSpectralOld_read]
  unfold originalRNPhysicalHeatSeed851 originalRNPhysicalCutSeed851 originalRNPhysicalCutSeedCode851
  rw [Encodable.encodek]
  rfl
theorem actualRNPhysicalBandRosterStep (j i:ℕ):
    w (actualRNPrimitiveRoster_step (actualRNPhysicalBandIndex I j) i)=S.resolution.band j (w i):=by
  unfold actualOriginalSpectralVectorRoster
  rw [actualRNPrimitiveRoster_step_read,actualRNPhysicalBandCode]
#print axioms actualRNPhysicalBandCode
#print axioms actualRNPhysicalBandRosterStep
end
end XuGap.NativeSchwartz
