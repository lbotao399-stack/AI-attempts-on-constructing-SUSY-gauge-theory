import Guarded.Choices
import Guarded.Measured
import SignedRows.InfiniteInputs

/-! Recover the original unsplit signed sum under the selected law. Count even the empty list once. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open PhysicalKeys
open SignedRows RetainedPaths
open GroupedPaths
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal
variable {Y Seed F B C K A H Fr De Tag Pr : Type}
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr]
    [DecidableEq C]
    {γ ι κ χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
local instance unsplitSeedEq (sites : Seed → Finset Y) (r : ℝ) :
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

variable {I Out J T : Type} [Countable I] [Fintype Out] {n : I → ℕ}
    (mo : MeasuredOwners V1 chart ratio score)
    (f : I → Out → chart → ℂ)
    (mf : ∀ i y, Measurable (f i y)) (nn : 0 ≤ B₀)
    (bd : ∀ u (v : Finset I), (∑ i ∈ v, ∑ y, ‖f i y u‖) ≤ B₀)
    (blocked : Seed → Finset T) (g : ∀ i : I, Fin (n i) → Record T J)
    (inner rare : J → chart → ℝ)
    (mi : ∀ j, Measurable (inner j)) (mr : ∀ j, Measurable (rare j))
    (hi : ∀ j z, inner j z ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ j z, rare j z ∈ Set.Icc (0:ℝ) 1)
    (inside : ∀ j z, rare j z ≠ 0 → inner j z = 1)

include o data mo mf nn bd mi mr hi hr inside in
theorem unsplit :
    let Fv := fun v : choices g => selectedPayload G1 V1 β ratio score chart
      (fun y u => piece blocked g inner rare u (fun i y => f i y u) v y)
    let Gv := selectedPayload G1 V1 β ratio score chart (fun y u => ∑' i, f i y u)
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    (∑' v, ∑ y, ∫⁻ u, ENNReal.ofReal ‖ρ u * Fv v y u‖) ≤
        integralPrice β Kc Dc ac R S k e x (ownerProduct G1 β c t * B₀) ∧
    (∀ v y, Integrable (fun u => ρ u * Fv v y u)) ∧
    (∀ y, HasSum (fun v => ∫ u, ρ u * Fv v y u) (∫ u, ρ u * Gv y u)) := by
  let a := fun (v : choices g) y (u : chart) =>
    piece blocked g inner rare u (fun i y => f i y u) v y
  have cost (u : chart) := choices_price blocked g inner rare u
    (fun j => hi j u) (fun j => hr j u) (fun j => inside j u) (fun i y => f i y u) (bd u)
  have meas (v : choices g) (y : Out) : Measurable (a v y) :=
    part_measurable blocked (g v.1) inner rare mi mr _ (mf v.1 y) v.2
  have recov : (fun y u => ∑' v, a v y u) = (fun y u => ∑' i, f i y u) := by
    funext y u
    exact (choices_sum blocked g inner rare u (fun j => hi j u) (fun j => hr j u)
      (fun j => inside j u) (fun i y => f i y u) (bd u) y).tsum_eq
  have ev := infinite_inputs G1 V1 o data a nn cost mo meas
  dsimp only at ev
  rw [recov] at ev
  exact ev

end
end XuGap.Guarded
#print axioms XuGap.Guarded.unsplit
