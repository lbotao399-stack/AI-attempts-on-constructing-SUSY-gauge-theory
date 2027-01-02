import Step05ActualFirstHeldMandatoryAffineValue432
import OriginalActualOwnerNativeAnchorAffineBind851

/-! Source candidate: original chart current and frozen mean are the
weighted affine values already read by the mandatory operator.
Divide exactly once to feed native unweighted physical residual prices.
This is a coordinate identity, not the missing Taylor estimate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualOwnerNativeAnchorAffineBind851
variable {N:ℕ+}{I F B H:Type}[Fintype I][DecidableEq I]
  [Fintype F][Fintype B][Fintype H]
variable (A:ActualFirstHeldPhysicalCoordinates N I (AffineSlot F B H))

def actualFirstHeldUnweightedFine432 (z:A.used→ℝ)(h:H)(f:F)(i:Fin 2)(c:Fin 3):ℝ :=
  actualFirstHeldAffineCurrent432 A z (h,.inl (f,i,c))/Real.sqrt (1/384:ℝ)

def actualFirstHeldUnweightedNoise432 (z:A.used→ℝ)(h:H)(b:B)(c:Fin 3):ℝ :=
  actualFirstHeldAffineCurrent432 A z (h,.inr (b,c))/Real.sqrt (1/384:ℝ)

def actualFirstHeldUnweightedMeanFine432 (h:H)(f:F)(i:Fin 2)(c:Fin 3):ℝ :=
  actualFirstHeldAffineMean432 A (h,.inl (f,i,c))/Real.sqrt (1/384:ℝ)

def actualFirstHeldUnweightedMeanNoise432 (h:H)(b:B)(c:Fin 3):ℝ :=
  actualFirstHeldAffineMean432 A (h,.inr (b,c))/Real.sqrt (1/384:ℝ)

theorem actualFirstHeldWeightedCurrent432 (z:A.used→ℝ)(h:H)(p:InputRow F B):
    weightedPhysicalAffine (1/384:ℝ)
      (actualFirstHeldUnweightedFine432 A z h) (actualFirstHeldUnweightedNoise432 A z h) p =
    actualFirstHeldAffineCurrent432 A z (h,p) := by
  have h0:Real.sqrt (1/384:ℝ)≠0:=ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  rcases p with ⟨f,i,c⟩|⟨b,c⟩
  · simp only [weightedPhysicalAffine,Sum.elim_inl,actualFirstHeldUnweightedFine432]
    field_simp [h0]
  · simp only [weightedPhysicalAffine,Sum.elim_inr,actualFirstHeldUnweightedNoise432]
    field_simp [h0]

theorem actualFirstHeldWeightedMean432 (h:H)(p:InputRow F B):
    weightedPhysicalAffine (1/384:ℝ)
      (actualFirstHeldUnweightedMeanFine432 A h) (actualFirstHeldUnweightedMeanNoise432 A h) p =
    actualFirstHeldAffineMean432 A (h,p) := by
  have h0:Real.sqrt (1/384:ℝ)≠0:=ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  rcases p with ⟨f,i,c⟩|⟨b,c⟩
  · simp only [weightedPhysicalAffine,Sum.elim_inl,actualFirstHeldUnweightedMeanFine432]
    field_simp [h0]
  · simp only [weightedPhysicalAffine,Sum.elim_inr,actualFirstHeldUnweightedMeanNoise432]
    field_simp [h0]

end Step17Source.Occupied.HardTwo
