import SignedRows.FiniteInputs

/-! The common chart allows a single absolute estimate followed by an unconditional sum identity for every signed exterior coefficient. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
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

variable {I : Type} (Bv : I → Out → chart → ℂ)
    (hB : 0 ≤ B₀)
    (hb : ∀ u (v : Finset I), ∑ i ∈ v, ∑ y, ‖Bv i y u‖ ≤ B₀)
    (hm : MeasuredOwners V1 chart ratio score)
    (meas : ∀ i y, Measurable (Bv i y))

omit [Fintype Y] [Fintype ι] [DecidableEq ι] [Fintype Out] in
theorem read_tsum (y : Out) (z : ι → ℝ) (ρ : ℂ) :
    (∑' i, ρ * selectedPayload G1 V1 β ratio score chart (Bv i) y z) =
      ρ * selectedPayload G1 V1 β ratio score chart (fun y u => ∑' i, Bv i y u) y z := by
  classical
  by_cases hz : z ∈ chart
  · simp only [selectedPayload, originalFullSelectedActualPayload851, GroupedPaths.clipped, dif_pos hz,
      tsum_mul_left, tsum_mul_right]
  · simp [selectedPayload, originalFullSelectedActualPayload851, GroupedPaths.clipped, hz]

include o data hB hb hm meas in
theorem infinite_inputs [Countable I] :
    let f := fun i => selectedPayload G1 V1 β ratio score chart (Bv i)
    let g := selectedPayload G1 V1 β ratio score chart (fun y u => ∑' i, Bv i y u)
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    let L := integralPrice β Kc Dc ac R S k e x (ownerProduct G1 β c t * B₀)
    (∑' i, ∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * f i y z‖) ≤ L ∧
    (∀ i y, Integrable (fun z => ρ z * f i y z)) ∧
    (∀ y, HasSum (fun i => ∫ z, ρ z * f i y z) (∫ z, ρ z * g y z)) := by
  classical
  intro f g ρ L
  have hv := finite_inputs G1 V1 o data Bv hB hb hm meas
  have h : (∑' i, ∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * f i y z‖) ≤ L :=
    finite_to_total (f := fun i y z => ρ z * f i y z) (fun v => (hv v).1)
  have hi (i : I) (y : Out) : Integrable (fun z => ρ z * f i y z) :=
    (hv {i}).2 i (by simp) y
  refine ⟨h,hi,fun y => ?_⟩
  have u := signed_interchange (f := fun i y z => ρ z * f i y z) integralPrice_finite hi h y
  simp only [f,read_tsum] at u
  exact u

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.read_tsum
#print axioms XuGap.SignedRows.infinite_inputs
