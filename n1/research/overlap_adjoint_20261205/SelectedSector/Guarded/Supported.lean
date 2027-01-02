import Guarded.SameChart

/-! An array of signed outputs supported on the required physical events inherits one price for their union with the already selected coordinate set. -/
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
local instance priceSeedEq (sites : Seed → Finset Y) (r : ℝ) :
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

variable (mo : MeasuredOwners V1 chart ratio score)
    (f : Out → chart → ℂ)
    (mf : ∀ y, Measurable (f y)) (nn : 0 ≤ B₀) (bd : ∀ z, ∑ y, ‖f y z‖ ≤ B₀)

include o data mo mf nn bd in
theorem supported (support : ∀ y z, f y z ≠ 0 → ∀ j ∈ U, large coord R z.val j) :
    let Fv := selectedPayload G1 V1 β ratio score chart f
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    let price := integralPrice β Kc Dc ac R S k (embed coord (old ∪ U)) x
      (ownerProduct G1 β c t * B₀)
    (∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * Fv y z‖) ≤ price ∧
    (∀ y, Integrable (fun z => ρ z * Fv y z)) := by
  have cost (z : domain coord U R chart) :
      ∑ y, ‖on_event coord U R f y z‖ ≤ B₀ := bd ⟨_,z.property.1⟩
  have eq := same_payload G1 V1 (β := β) (ratio := ratio) (score := score) coord U f support
  have meas : ∀ y, Measurable (selectedPayload G1 V1 β ratio score
      (domain coord U R chart) (on_event coord U R f) y) := by
    intro y
    rw [eq]
    exact mo.payload G1 V1 β f mf y
  have r := (owners_on G1 V1 coord U o).integrate G1 V1 (narrow coord old U R data)
    (on_event coord U R f) nn cost meas
  dsimp only at r
  simp_rw [eq] at r
  exact ⟨r.1,r.2.1⟩

end
end XuGap.Guarded
#print axioms XuGap.Guarded.supported
