import SignedRows.AbsoluteIntegral
import GroupedPaths.MeasuredClip

/-! Integrate all exterior outputs for any finite set of input words. The original mandatory and frozen product is paid just once. -/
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

include o data hB hb hm meas in
theorem finite_inputs (v : Finset I) :
    let f := fun i => selectedPayload G1 V1 β ratio score chart (Bv i)
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    let L := integralPrice β Kc Dc ac R S k e x (ownerProduct G1 β c t * B₀)
    (∑ i ∈ v, ∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * f i y z‖) ≤ L ∧
    (∀ i ∈ v, ∀ y, Integrable (fun z => ρ z * f i y z)) := by
  intro f ρ L
  let base : (↥v × Out) → chart → ℂ := fun j => Bv j.1.val j.2
  have price (z : chart) : ∑ j, ‖base j z‖ ≤ B₀ := by
    rw [Fintype.sum_prod_type]
    change ∑ i ∈ v.attach, ∑ y : Out, ‖Bv i.val y z‖ ≤ B₀
    rw [Finset.sum_attach v (fun i => ∑ y, ‖Bv i y z‖)]
    exact hb z v
  obtain ⟨bound,ht,_⟩ := o.integrate G1 V1 data base hB price
    (hm.payload G1 V1 β base (fun j => meas j.1.val j.2))
  refine ⟨?_,fun i hi y => ht (⟨i,hi⟩,y)⟩
  rw [Fintype.sum_prod_type] at bound
  rw [← Finset.sum_attach v (fun i => ∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * f i y z‖)]
  exact bound

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.finite_inputs
