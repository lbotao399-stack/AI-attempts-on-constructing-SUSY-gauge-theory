import SeedIntegral.Remove

/-! The true broad profile enforces the plateau of each omitted cutoff. Non-strict separation of the two radii suffices. -/
namespace XuGap.SeedIntegral
noncomputable section
open scoped BigOperators

open SeedJets
open SeedBudget
open ActualFiniteSU2OverlapU01
open AxialCopies (bad)
open PatchGap (Plaquette)
open Filter Topology
open FrozenLog (Profile)
variable {l m : ℕ} [NeZero l] [NeZero m] {V : Config m} {δ r t : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}
    {tree : Finset (Link (l*m))}
    (χ : Profile) {c D W : ℝ}
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := torus m
open ActualGeneratedComponentIntegrated851 ActualEnergyOccurrence851 ActualSelectedEnergyRoster851
open ActualGeneratedMandatorySplit851
open GroupedPaths
open KernelJets (mandatory)
variable {F B C K A H : Type} [Fintype H] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [DecidableEq C] [DecidableEq F] [DecidableEq B]
    (d : Anchors m F B C K A H) (s : Choices) {J T : Type} [Fintype J] [Fintype T]
    {g₀ g : ℝ} {β : ℂ}
    {ι : Type} (W₀ : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := Link (l*m)) (Tag := Site m ⊕ Link m)
      (Pr := Profiles l m (regular l V δ fine block tree r)))
local notation "G" => geometry l V δ fine block tree r d
local notation "S" => regular l V δ fine block tree r
open MovingWindows (blocks base)
open HeldChart (moving)
open OrderedLinks (ordered slots)
open PhysicalWindows (Coordinate)
open ActualPhysicalWindowResidual851
open Step17Source.Occupied.Marked
variable {n N : ℕ} [Fintype ι] {domain : Set (ι → ℝ)}
    (loc : ι ↪ Coordinate (l*m)) {J₀ : Type} [DecidableEq J₀]
    (links : J₀ ↪ Link (l*m)) (order : J₀ × Fin 3 ≃ ι) (held : Finset J₀)
    (Y₀ : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a₀ : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (h : Fin n → Link m → Fin 3 → ℝ)
    (physical : Config m → ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := Link (l*m)) (Tag := Site m ⊕ Link m)
      (Pr := Profiles l m (regular l V δ fine block tree r)))

variable {d' : ℕ} (plan : ProtectedIntegral.Plan held (Fin d')) {selected : Finset J₀}
    (broad : Broad loc links order Y₀ a₀ O h physical g t c selected)
    (drop : Fin d' → Finset J₀)
    (covered_drop : ∀ i, ∀ j ∈ plan.uses i, j ∈ drop i → j ∈ selected ∧ 2*c ≤ plan.width i)

omit [DecidableEq F] [DecidableEq B] [DecidableEq J₀] in
include broad covered_drop in
theorem redundant (β : ℂ) :
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
      ∀ y, seedFactor d physical β Z y ≠ 0 → ∀ i, ∀ j ∈ plan.uses i, j ∈ drop i →
        ProtectedIntegral.cutoff (plan.width i) t
          (HeldChart.basepoint order Z (blocks Y₀ a₀ O loc order) g y j) = 1 := by
  filter_upwards [broad.profile] with w hw
  intro Z y nz i j hj del
  obtain ⟨hj',sep⟩ := covered_drop i j hj del
  have v : visits l V δ fine block S r
      (guard (l := l) (m := m) ⟨links j,broad.live j hj'⟩) := broad.visit j hj'
  have e := SeedJets.required G (physical Z) nz _ ((nearby _).mp v)
  have nz' : ProtectedIntegral.cutoff c t
      (HeldChart.basepoint order Z (blocks Y₀ a₀ O loc order) g y j) ≠ 0 := (hw y j hj') ▸ e
  apply ProtectedIntegral.plateau (plan.positive i) broad.scale
  have hc := broad.positive
  have ht := broad.scale
  by_contra! no
  exact nz' (ProtectedIntegral.outside hc ht ((pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right sep ht.le) 2).trans no.le))

end
end XuGap.SeedIntegral
#print axioms XuGap.SeedIntegral.redundant
