import HeldChart.Series
import KernelJets.Generated
import InteriorJets.Held

/-! The moving raw position is used in the selected monomials and all radial tests. The compulsory product and signed word use the fixed observed data. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open GroupedPaths Filter Topology WickJets
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix ActualFiniteSU2OverlapU01
open KernelJets InteriorJets Guarded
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

variable {γ : Type} [Fintype γ] (sel : Selection γ ι N u)
    {J χ T : Type} [Fintype χ] (coord : J × χ ↪ ι) (blocked : Seed → Finset T)
    {n : ℕ} (g : Fin n → Record T J) (R d : ℝ) (p : picks g) (b : chart → E → ℂ)

def payload (β : ℂ) (z : chart) (w : E) (y : ι → ℝ) :=
  split coord blocked g R d (fun _ : E => y)
    (fun _ => mandatory G1 (V w) β z.val *
      (∏ i, (Complex.exp (sel.coefficient i w * (monomial (sel.endpoints i) y:ℂ)) - 1)) *
      b z w) p w

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (order : J₀ × Fin 3 ≃ ι)
    (s : Finset J₀) (U : E → J₀ → SU2) (a : E → J₀ → Fin 3 → ℝ)
    (A₀ : E → Matrix ι ι ℝ) {g₀ : ℝ}

omit [Fintype Y] [Fintype J₀] in
theorem payload_eq {Z : chart → E → ι → ℝ} (hZ : Z = argument order s u U a g₀)
    {dim : ℕ} (count : dim = 3*s.card) :
    fixedLaw order s u U a A₀ β g₀ (payload G1 V sel coord blocked g R d p b β) =
      fun z => split coord blocked g R d (Z z)
        (fun w => generated G1 V sel A₀ β Z (haar order s u U a g₀) g₀ dim z w * b z w) p := by
  subst dim Z
  funext z w
  simp only [fixedLaw,payload,split,part,Guarded.weight,Guarded.branch,Guarded.profile,Guarded.telescopeAt,generated,
    ratios,Complex.real_smul]
  ring

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.payload
#print axioms XuGap.HeldChart.payload_eq
