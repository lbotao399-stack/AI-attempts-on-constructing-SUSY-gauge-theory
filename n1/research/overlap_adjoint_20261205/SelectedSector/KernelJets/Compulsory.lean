import KernelJets.Roster

/-! The original raw and annular owner numerics give the seed gain for the full derivative family. The gain is unchanged by zero likelihoods or zero profile values. -/
namespace XuGap.KernelJets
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
variable (v : OwnerMotion G1 V N u β chart D) (hn : 1 ≤ N)
variable {γ : Type} {rat : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (o : RealizedOwners G1 (V u) β c t chart) (m : MeasuredOwners (V u) chart rat score)
    (realPart : 0 < β.re)

omit [DecidableEq ι] in
include v hn o m realPart in
theorem compulsory :
    Variation N u (ownerRate G1 N D) (fun _ => ownerProduct G1 β c t)
      (fun (z : chart) w => mandatory G1 (V w) β z.val) := by
  have a := remove G1 (V u) o
  have h := fixed (K := N) (u := u) (fun z : chart => mandatory G1 (withoutProfiles (V u)) β z.val)
    (mandatory_measured G1 (V u) m β)
    (P := fun _ => ownerProduct G1 β c t)
    (fun z => a.bound G1 _ realPart z.val z.property)
  have r := h.mul (all_adjustments G1 V v hn)
  simp only [zero_add,mul_one] at r
  simp_rw [mandatory_eq G1 V v]
  exact r

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.compulsory
