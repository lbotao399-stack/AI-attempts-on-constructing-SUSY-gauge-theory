import XuGap.OriginalRNPhysicalBasisGrade851
import XuGap.ActualCommonRNSpectralOriginalClosureAE
namespace XuGap.NativeSchwartz
noncomputable section
open Set
variable {H K ι J I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 [Encodable J] [Encodable I] (L:I→Momentum→Momentum) {S:JointSpectrum H}
 (B:ℕ→H→L[ℂ]H) (M:ι→OriginalU06HeatFamily851 S) (b:J→ι)
 (F:ContinuumFields S.resolution ι) (nΓ:ℕ) (hΓ:B nΓ=F.grade.sign)
local notation "D" => actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))
local notation "g" => actualRNPrimitiveRoster_step (originalRNPhysicalOldCode851 J I nΓ)
include hΓ in
theorem actualRNPhysicalGradeCode:
    D (originalRNPhysicalOldCode851 J I nΓ)=F.grade.sign:=
  (originalRNPhysicalOldRead851 L B (M ∘ b) nΓ).trans hΓ
include hΓ in
theorem actualRNPhysicalGradeStep (base:ℕ→H) (i:ℕ):
    actualOriginalSpectralVectorRoster (S:=S) base (originalRNPhysicalHeatSeed851 L B (M ∘ b)) (g i)=
      F.grade.sign (actualOriginalSpectralVectorRoster (S:=S) base (originalRNPhysicalHeatSeed851 L B (M ∘ b)) i):=by
  unfold actualOriginalSpectralVectorRoster
  rw [actualRNPrimitiveRoster_step_read,actualRNPhysicalGradeCode L B M b F nΓ hΓ]
variable {v:ℕ→K}
 (C:ActualRNClosureSpectrum S (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))) v
    actualRNPrimitiveRoster_step (actualCompleteSpectralReal_mem S (originalRNPhysicalHeatSeed851 L B (M ∘ b))))
theorem actualRNPhysicalSelectedGradeStep (i:ℕ):
    originalRNPhysicalBasisGrade851 L B M b C F nΓ hΓ (v i)=v (g i):=by
  rw [←C.basis (originalRNPhysicalOldCode851 J I nΓ) i]
  unfold originalRNPhysicalBasisGrade851
  exact congrArg (fun z:closure (range D)=>C.R z (v i)) (Subtype.ext (actualRNPhysicalGradeCode L B M b F nΓ hΓ).symm)
#print axioms actualRNPhysicalGradeCode
#print axioms actualRNPhysicalGradeStep
#print axioms actualRNPhysicalSelectedGradeStep
end
end XuGap.NativeSchwartz
