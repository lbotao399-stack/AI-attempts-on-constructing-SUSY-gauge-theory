import Guarded.Events
import GroupedPaths.OwnerOutputs
import GroupedPaths.MeasuredClip

/-! On the support of a simultaneous event the restriction is exact for the same mandatory, frozen and ratio factors. No Gaussian normalization or chart extension is made. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open GroupedPaths
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal
variable {Y Seed F B C K A H Fr De Tag Pr Out J : Type} [Fintype Out] [DecidableEq J]
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr]
    [DecidableEq C]
    {γ ι χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype χ]
local instance restrictSeedEq (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}
variable {Kc Dc ac R S B₀ : ℝ} {k : ℕ} (coord : J × χ ↪ ι) (old U : Finset J)
    {Q C0 : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (o : RealizedOwners G1 V1 β c t chart)
    (data : GaussianData Q C0 β Kc Dc ac R S k (embed coord old) d x ratio score chart)


def owners_on (o : RealizedOwners G1 V1 β c t chart) :
    RealizedOwners G1 V1 β c t (domain coord U R chart) :=
  { o with numeric := fun p hp z hz => o.numeric p hp z hz.1 }

def on_event (R : ℝ) (f : Out → chart → ℂ) (y : Out) (z : domain coord U R chart) :=
  f y ⟨z.val,z.property.1⟩

variable (f : Out → chart → ℂ)
    (support : ∀ y z, f y z ≠ 0 → ∀ j ∈ U, large coord R z.val j)

omit [Fintype Y] [DecidableEq J] [Fintype Out] [DecidableEq ι] [Fintype ι] in
include support in
theorem same_clip (y : Out) (z : ι → ℝ) :
    GroupedPaths.clipped (domain coord U R chart) (on_event coord U R f) y z = GroupedPaths.clipped chart f y z := by
  classical
  by_cases h : z ∈ domain coord U R chart
  · rw [GroupedPaths.clipped,dif_pos h,GroupedPaths.clipped,dif_pos h.1]
    rfl
  rw [GroupedPaths.clipped,dif_neg h,GroupedPaths.clipped]
  split
  next h' =>
    exact (by_contra fun nz => h ⟨h',support y ⟨z,h'⟩ nz⟩ : f y ⟨z,h'⟩ = 0).symm
  next => rfl

omit [Fintype Y] [DecidableEq J] [Fintype Out] [DecidableEq ι] [Fintype ι] in
include support in
theorem same_payload (y : Out) :
    selectedPayload G1 V1 β ratio score (domain coord U R chart) (on_event coord U R f) y =
      selectedPayload G1 V1 β ratio score chart f y := by
  funext z
  simp only [selectedPayload,originalFullSelectedActualPayload851,same_clip coord U f support]

end
end XuGap.Guarded
#print axioms XuGap.Guarded.owners_on
#print axioms XuGap.Guarded.on_event
#print axioms XuGap.Guarded.same_clip
#print axioms XuGap.Guarded.same_payload
