import SeedIntegral.Germ

/-! A held block queried by a compulsory broad profile lies in the inner return chart whenever the physical product survives. No optional occurrence is needed to protect this block. -/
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

def guard {reg : Finset (Link (l*m))} (i : ↥reg) : Profiles l m reg :=
  .inr (.inr (.inr (.inl i)))

structure Broad (g t c : ℝ) (selected : Finset J₀) : Prop where
  positive : 0 < c
  scale : 0 < t
  fits : 2*c*t ≤ HeldChart.radius
  live : ∀ j ∈ selected, links j ∈ S
  visit : ∀ j ∈ selected, SeedJets.near l V δ fine block (304*r)
    (SeedBudget.endpoints l m (AxialCopies.center l) (links j))
  profile : ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
    ∀ y j, ∀ hj : j ∈ selected,
      (physical Z).profile y (guard (l := l) (m := m) ⟨links j,live j hj⟩) =
        ProtectedIntegral.cutoff c t (HeldChart.basepoint order Z (blocks Y₀ a₀ O loc order) g y j)

variable {selected : Finset J₀}
    (broad : Broad loc links order Y₀ a₀ O h physical g t c selected)

omit [DecidableEq F] [DecidableEq B] [DecidableEq J₀] in
include broad in
theorem supported_by_seed (β : ℂ) :
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
      ∀ y, seedFactor d physical β Z y ≠ 0 → HeldChart.inner order selected (blocks Y₀ a₀ O loc order) g Z y := by
  filter_upwards [broad.profile] with w hw
  intro Z y nz j hj
  have v : visits l V δ fine block S r
      (guard (l := l) (m := m) ⟨links j,broad.live j hj⟩) := broad.visit j hj
  have e := SeedJets.required G (physical Z) nz _ ((nearby _).mp v)
  exact (ProtectedIntegral.inside broad.positive broad.scale
    ((hw y j hj) ▸ e)).trans broad.fits

omit [DecidableEq F] [DecidableEq B] [DecidableEq J₀] in
include broad in
theorem inner (β : ℂ) : ObservedIntegral.Inner loc order selected g V h Y₀ a₀ O
    (fun _ : Unit => seedFactor d physical β) := by
  filter_upwards [supported_by_seed d loc links order Y₀ a₀ O h physical broad β] with w hw
  exact fun _ => hw

end
end XuGap.SeedIntegral
#print axioms XuGap.SeedIntegral.guard
#print axioms XuGap.SeedIntegral.Broad
#print axioms XuGap.SeedIntegral.supported_by_seed
#print axioms XuGap.SeedIntegral.inner
