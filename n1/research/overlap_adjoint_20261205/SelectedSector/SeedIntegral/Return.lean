import SeedIntegral.Integral

/-! Reindex all six physical rows, affine values, determinant logarithms, likelihoods, profiles and frozen denominators at the actual returned Gaussian argument. -/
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

def reindex (φ : (ι → ℝ) → (ι → ℝ)) :
    ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := Link (l*m)) (Tag := Site m ⊕ Link m)
      (Pr := Profiles l m (regular l V δ fine block tree r)) where
  rows := W₀.rows ∘ φ
  cur := W₀.cur ∘ φ
  mean := W₀.mean ∘ φ
  sg := W₀.sg ∘ φ
  detLog := W₀.detLog ∘ φ
  likelihood := W₀.likelihood ∘ φ
  profile := W₀.profile ∘ φ

def pullback (g : ℝ) (w : Fin n → ℝ) :=
  let Z := ordered (slots h) V 1 w
  reindex (physical Z) (moving order held V (base links) (blocks Y₀ a₀ O loc order) g Z)

def seedFactor (β : ℂ) (Z : Config m) (y : ι → ℝ) := mandatory G (physical Z) β y

omit [DecidableEq F] [DecidableEq B] in
theorem returned (y : domain) (w : Fin n → ℝ) :
    mandatory G (pullback loc links order held Y₀ a₀ O h physical g w) β y.val =
      ObservedIntegral.read loc links order held g V Y₀ a₀ O (seedFactor d physical β)
        y (ordered (slots h) V 1 w) := by
  rfl

end
end XuGap.SeedIntegral
#print axioms XuGap.SeedIntegral.reindex
#print axioms XuGap.SeedIntegral.pullback
#print axioms XuGap.SeedIntegral.seedFactor
#print axioms XuGap.SeedIntegral.returned
