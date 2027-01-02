import SeedIntegral.Return

/-! The derivative bound for the actual energy stage yields a germ of the physical seed factor in the observation integral, with its full typed cardinality. -/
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
variable {L P M R Y : ℝ} {γ : Type} {rat : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
variable (a₁ : Input (l := l) (m := m) (E := Fin n → ℝ) domain)
    (v : Moving χ (pullback loc links order held Y₀ a₀ O h physical g) a₁ D W c t R N (0 : Fin n → ℝ))
    (cap : ProtectedIntegral.Uniform N c Y)
    (nearness : Near l V δ fine block tree r d)
    (meas : ∀ w, MeasuredOwners (pullback loc links order held Y₀ a₀ O h physical g w) domain rat score)
variable {nf nb nc nk na q : ℕ} {p : Comparison} {Z : ℝ}
    (hn : 1 ≤ N) (effective : ‖β*(g:ℂ)^2‖ ≤ s.D)
    (band : Band p g₀ g r t β)
    (locality : LocalRows d nf nb nc nk na)
    (choice : Late l s J T N (multiplicity l (Fintype.card H) nf nb nc nk na) (q+2)
      (coefficient χ N s.D P Y v.noise_pos) g₀ g r t c β)
    (zpos : 0 ≤ Z)
    (hM : M ≤ (1/g)^q*Z) (hR : R ≤ (1/g)^q*Z)
    (row : RowJets d (pullback loc links order held Y₀ a₀ O h physical g) N (0 : Fin n → ℝ) domain M P
      (coefficient χ N s.D P Y v.noise_pos*(1/g)^(q+2)*Z))
    (hr : 3 ≤ r) (small : r*t ≤ 1) (hD : 2*D ≤ 1)
    (hcost : SeedAnnulus.coefficient nc na L ≤ s.outer)
    (source : ∀ᶠ w in 𝓝 (0 : Fin n → ℝ), ∀ z : domain, active (V := V) (δ := δ) (r := r) (fine := fine)
      (block := block) (tree := tree) a₁ D W c t z w →
      Nonempty (ReadAt (pullback loc links order held Y₀ a₀ O h physical g w) (standard s) J T β z.val) ∧
      Nonempty (SeedEnergy.Stage d s (pullback loc links order held Y₀ a₀ O h physical g w) locality (a₁.held z) (a₁.current z w)
        (a₁.predictor z) D W t L g₀ z.val))

include cap nearness meas hn effective band locality choice zpos hM hR row hr small hD hcost source in
theorem germ :
    MovingRatios.Germ N V h Z (fun _ : domain => Real.exp (-p.δ*s.reserve*(t/g)^2*
      (fine.card + (block.card + ((bad V δ).card:ℝ)))/4))
      (ObservedIntegral.read loc links order held g V Y₀ a₀ O (seedFactor d physical β)) := by
  exact ⟨_,SeedEnergy.actual χ d s (pullback loc links order held Y₀ a₀ O h physical g) a₁ v cap nearness meas hn effective band locality choice
    zpos hM hR row hr small hD hcost source,Eventually.of_forall fun w y =>
      returned d loc links order held Y₀ a₀ O h physical y w⟩

end
end XuGap.SeedIntegral
#print axioms XuGap.SeedIntegral.germ
