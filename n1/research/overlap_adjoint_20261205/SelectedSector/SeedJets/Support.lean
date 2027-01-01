import SeedJets.Shifts

/-! The physical seed price for the full jet uses local energy only at nonzero products, uniformly on one parameter neighborhood. No sign or lower bound for a profile is required. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open GroupedPaths Filter Topology WickJets
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal ContDiff
variable {Y Seed F B C K A H Fr De Tag Pr : Type}
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr] [DecidableEq C]
    {ι : Type} [Fintype ι] [DecidableEq ι]
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E} {N : ℕ}
    (V : E → ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
    {D : ℝ}

open KernelJets

variable {γ : Type} {rat : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (v : OwnerMotion G1 V N u β chart D) (hn : 1 ≤ N)
    (m : MeasuredOwners (V u) chart rat score)
    {P : chart → ℝ} (hp : ∀ z, 0 ≤ P z)
    (hs : ∀ᶠ w in 𝓝 u, ∀ z : chart, mandatory G1 (V w) β z.val ≠ 0 →
      ‖mandatory G1 (withoutProfiles (V w)) β z.val‖ ≤ P z)

omit [Fintype Y] [DecidableEq ι] in
include v hn m hp hs in
theorem support :
    KernelJets.Variation N u (ownerRate G1 N D) P
      (fun (z : chart) w => mandatory G1 (V w) β z.val) := by
  simp_rw [mandatory_eq G1 V v]
  apply local_price (all_adjustments G1 V v hn) (back G1 V v hn) (mandatory_measured G1 (V u) m β)
    hp (fun z => center G1 V u β z.val)
  filter_upwards [hs] with w hw z h
  have hx := hw z (by rw [mandatory_eq G1 V v]; exact h)
  rw [recover G1 V v z w,norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.support
