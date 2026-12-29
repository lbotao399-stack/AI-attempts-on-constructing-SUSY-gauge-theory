import XuGap.OriginalRNPhysicalHeatRoster851
import XuGap.ActualCommonRNSpectralOriginalClosureAE
import XuGap.ActualCommonRNActualGroundCut
namespace XuGap.NativeSchwartz
noncomputable section
open Set Filter Topology
variable {H ι I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Encodable I] [Encodable ι] (L:I→Momentum→Momentum) {S:JointSpectrum H}
  (M:ι→OriginalU06HeatFamily851 S) (base:ℕ→H) (B:ℕ→H→L[ℂ]H)
local notation "B0" => originalRNPhysicalHeatSeed851 L B M
local notation "D" => actualCompleteSpectralSeed S B0
local notation "w" => actualOriginalSpectralVectorRoster (S:=S) base B0
def originalRNPhysicalGroundIndex851 (I:Type) [Encodable I]:ℕ:=
  actualCompleteSpectralOldCode (originalRNPhysicalCutSeedCode851 (.inr 0:OriginalRNPhysicalCutIndex851 I))
theorem originalRNPhysicalGroundCode851:
    D (originalRNPhysicalGroundIndex851 I)=S.cut 0:=by
  unfold originalRNPhysicalGroundIndex851
  rw [actualCompleteSpectralOld_read]
  unfold originalRNPhysicalHeatSeed851 originalRNPhysicalCutSeed851 originalRNPhysicalCutSeedCode851
  rw [Encodable.encodek]
  simp [originalRNPhysicalCutSeedEval851,originalRNPhysicalCutSymbol851,JointSpectrum.cut]

theorem originalRNPhysicalGroundRosterStep851 (i:ℕ):
    w (actualRNPrimitiveRoster_step (originalRNPhysicalGroundIndex851 I) i)=S.cut 0 (w i):=by
  unfold actualOriginalSpectralVectorRoster
  rw [actualRNPrimitiveRoster_step_read,originalRNPhysicalGroundCode851]

theorem originalRNPhysicalRosterAnchor851:w 0=base 0:=by
  have he:Encodable.encode (([]:List ℕ),(0:ℕ))=0:=by
    rw [Encodable.encode_prod_val,Encodable.encode_list_nil]
    rfl
  unfold actualOriginalSpectralVectorRoster
  rw [←he,actualRNPrimitiveRoster_code]
  rfl
#print axioms originalRNPhysicalGroundCode851
#print axioms originalRNPhysicalGroundRosterStep851
#print axioms originalRNPhysicalRosterAnchor851
end
end XuGap.NativeSchwartz
