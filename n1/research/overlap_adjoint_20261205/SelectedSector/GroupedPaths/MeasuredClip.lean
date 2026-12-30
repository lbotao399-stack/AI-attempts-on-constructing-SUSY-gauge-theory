import GroupedPaths.MeasuredOwners

/-! The chart indicator is applied to the complete signed product. Measurability of the factors off that chart is unnecessary. -/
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
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}

variable {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}

omit [Fintype Y] [Fintype ι] [DecidableEq ι] [Fintype Out] in
theorem MeasuredOwners.payload (d : MeasuredOwners V1 chart ratio score)
    (β : ℂ) (base : Out → chart → ℂ) (m : ∀ y, Measurable (base y)) (y : Out) :
    Measurable (selectedPayload G1 V1 β ratio score chart base y) := by
  classical
  have p : Measurable (fun z : chart =>
      selectedPayload G1 V1 β ratio score chart base y z.val) := by
    simp only [selectedPayload, originalFullSelectedActualPayload851, clipped, dif_pos
      (Subtype.property _), Subtype.coe_eta]
    exact ((((Finset.measurable_fun_prod _ (fun l _ => d.mandatory G1 V1 β l)).mul
      (Finset.measurable_fun_prod _ (fun _ _ => d.frozen.inv))).mul
      (Finset.measurable_fun_prod _ (fun i _ => d.ratios i))).mul (m y)).mul d.mark
  have q : Measurable (fun z : ↥chartᶜ =>
      selectedPayload G1 V1 β ratio score chart base y z.val) := by
    have eq : (fun z : ↥chartᶜ => selectedPayload G1 V1 β ratio score chart base y z.val) =
        fun _ => 0 := by
      funext z
      have h : z.val ∉ chart := z.property
      simp [selectedPayload, originalFullSelectedActualPayload851, clipped, h]
    rw [eq]
    exact measurable_const
  have b := p.dite q d.domain
  simpa only [dite_eq_ite, ite_self] using b

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.MeasuredOwners.payload
