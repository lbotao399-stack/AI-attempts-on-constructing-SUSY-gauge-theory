import SignedRows.InfiniteInputs

/-! Pay the additional homogeneous reserve inside the same clipped Gaussian integral. No extra occurrence of the owner product is introduced. -/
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
    (hm : MeasuredOwners V1 chart ratio score)
    (meas : ∀ i y, Measurable (Bv i y))

    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ u (v : Finset I), ∑ i ∈ v, ∑ y, w i * ‖Bv i y u‖ ≤ B₀)

omit [Fintype Y] [Fintype ι] [DecidableEq ι] [Fintype Out] in
theorem weighted_payload (i : I) (y : Out) (z : ι → ℝ) (ρ : ℂ) :
    ρ * selectedPayload G1 V1 β ratio score chart
      (fun y u => (w i:ℂ) * Bv i y u) y z =
    (w i:ℂ) * (ρ * selectedPayload G1 V1 β ratio score chart (Bv i) y z) := by
  classical
  by_cases hz : z ∈ chart
  · simp only [selectedPayload, originalFullSelectedActualPayload851, GroupedPaths.clipped,
      dif_pos hz, mul_assoc, mul_left_comm, mul_comm]
  simp [selectedPayload, originalFullSelectedActualPayload851, GroupedPaths.clipped, hz]

include o data hB hm meas hw hb in
theorem weighted_inputs [Countable I] :
    let f := fun i => selectedPayload G1 V1 β ratio score chart (Bv i)
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    (∑' i, ∑ y, ∫⁻ z, ENNReal.ofReal (w i * ‖ρ z * f i y z‖)) ≤
      integralPrice β Kc Dc ac R S k e x (ownerProduct G1 β c t * B₀) := by
  let W := fun i y u => (w i:ℂ) * Bv i y u
  have bound (u : chart) (v : Finset I) : ∑ i ∈ v, ∑ y, ‖W i y u‖ ≤ B₀ := by
    simp only [W, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _)]
    exact hb u v
  have cost := (infinite_inputs G1 V1 o data W hB bound hm
    (fun i y => (meas i y).const_mul _)).1
  simp only [W, weighted_payload, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hw _)] at cost ⊢
  exact cost

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.weighted_payload
#print axioms XuGap.SignedRows.weighted_inputs
