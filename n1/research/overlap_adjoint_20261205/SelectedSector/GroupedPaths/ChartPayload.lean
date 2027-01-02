import GroupedPaths.AggregateIntegral

/-! The domain is the actual chart intersected with the selected event. Only the original mandatory, frozen and ratio product is used. Outside the domain the word is zero, so no extension of an inverse or a price estimate is required. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal
variable {Y Seed F B C K A H Fr De Tag Pr Out : Type}
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr]
    [DecidableEq C] [Fintype Out]
    {γ ι κ χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
local instance (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable (β : ℂ) (ratio : γ → (ι → ℝ) → ℂ) (score : (ι → ℝ) → ℂ)
    (chart : Set (ι → ℝ)) (base : Out → chart → ℂ)

def clipped (y : Out) (z : ι → ℝ) : ℂ := by
  classical
  exact if h : z ∈ chart then base y ⟨z,h⟩ else 0

def selectedPayload (y : Out) : (ι → ℝ) → ℂ :=
  originalFullSelectedActualPayload851 G1.sites G1.r G1.kind G1.anchors
    (actualMandatoryValue G1 V1 β) G1.frozen (actualFrozenValue V1) ratio
    (clipped chart base y) score

omit [DecidableEq ι] [Fintype ι] [Fintype Y] in
theorem selected_off (z : ι → ℝ) (hz : z ∉ chart) :
    allOutputs (selectedPayload G1 V1 β ratio score chart base) z = 0 := by
  simp [allOutputs, selectedPayload, originalFullSelectedActualPayload851, clipped, hz]

omit [DecidableEq ι] [Fintype ι] [Fintype Y] in
theorem selected_on (z : ι → ℝ) (hz : z ∈ chart) :
    ‖allOutputs (selectedPayload G1 V1 β ratio score chart base) z‖ =
      ‖(∏ l ∈ originalFullMandatoryAll851 G1.sites G1.r G1.kind G1.anchors,
        actualMandatoryValue G1 V1 β l z) * (∏ l ∈ G1.frozen, actualFrozenValue V1 l z)‖ *
        ‖∏ g, ratio g z‖ * (∑ y, ‖base y ⟨z,hz⟩‖) * ‖score z‖ := by
  simp only [allOutputs_norm, selectedPayload, originalFullSelectedActualPayload851, clipped,
    dif_pos hz, norm_mul, Finset.mul_sum, Finset.sum_mul]

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.clipped
#print axioms XuGap.GroupedPaths.selectedPayload
#print axioms XuGap.GroupedPaths.selected_off
#print axioms XuGap.GroupedPaths.selected_on
