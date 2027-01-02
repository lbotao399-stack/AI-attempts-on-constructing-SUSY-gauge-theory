import GroupedPaths.GaussianOutputs

/-! Use the actual generated mandatory and frozen rows for each realized owner. The integral has a single product of the corresponding seed prices, including for charts with unbounded complement. -/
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
variable {Kc Dc ac R S B₀ : ℝ} {k : ℕ} {e : κ × χ ↪ ι}
    {Q C0 : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (o : RealizedOwners G1 V1 β c t chart)
    (data : GaussianData Q C0 β Kc Dc ac R S k e d x ratio score chart)

include o data in
theorem RealizedOwners.integrate (base : Out → chart → ℂ)
    (hB : 0 ≤ B₀) (cost : ∀ z, ∑ y, ‖base y z‖ ≤ B₀)
    (hf : ∀ y, Measurable (selectedPayload G1 V1 β ratio score chart base y)) :
    let f := selectedPayload G1 V1 β ratio score chart base
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    let L := integralPrice β Kc Dc ac R S k e x (ownerProduct G1 β c t * B₀)
    (∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * f y z‖) ≤ L ∧
    (∀ y, Integrable (fun z => ρ z * f y z)) ∧
    ENNReal.ofReal (∑ y, ‖∫ z, ρ z * f y z‖) ≤ L := by
  have po : 0 ≤ ownerProduct G1 β c t := ownerProduct_nn G1
  apply data.integrate _ (mul_nonneg po hB) hf (selected_off _ _ _ _ _ _ _)
  intro z hz
  rw [selected_on _ _ _ _ _ _ _ _ hz]
  have owner := o.bound G1 V1 data.realPart z hz
  have rp : ‖∏ g, ratio g z‖ ≤ ∏ g, ratioPrice d x g z := by
    rw [norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun g _ => data.ratioBound g z hz)
  have hh := mul_le_mul owner rp (norm_nonneg _) po
  have h := mul_le_mul hh (cost ⟨z,hz⟩) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hh)
  refine (mul_le_mul h (data.scoreBound z hz) (norm_nonneg _) ?_).trans_eq ?_
  · exact mul_nonneg ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hh) hB
  · ring

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.RealizedOwners.integrate
