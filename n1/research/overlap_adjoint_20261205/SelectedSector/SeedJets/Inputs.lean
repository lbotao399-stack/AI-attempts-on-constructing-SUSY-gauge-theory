import SeedJets.Collar

/-! The underlying held fine field, predictor and decisions at each sample are shared by all parameter values. The coarse field and chart displacement may move. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open SeedBudget
open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
open ActualNativeFaceSelectorBall851 (nativeSupDist)
open AxialCopies (bad incident cell)
open PatchGap (Plaquette)
open PhysicalWindows (liveLinks)
open NativeSchwartz
open Filter Topology WickJets
open FrozenLog (Profile)
open ActualNativeCurvatureChord851 (chord)
variable {l m : ℕ} [NeZero l] [NeZero m] {V : Config m} {δ r t : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}
    {tree : Finset (Link (l*m))}
    (χ : Profile) {c D W : ℝ} {A₀ : Config (l*m)} {Q : Config m}
    {covered : Finset (Site (l*m))} {reg : Finset (Link (l*m))}
    {a : Link (l*m) → Fin 3 → ℝ} {U : Config m}
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := torus m
open ActualGeneratedComponentIntegrated851 ActualEnergyOccurrence851 ActualSelectedEnergyRoster851
open ActualGeneratedMandatorySplit851
open GroupedPaths
open KernelJets (mandatory withoutProfiles ownerRate OwnerMotion)
variable {F B C K A H : Type} [Fintype H] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [DecidableEq C]
    (d : Anchors m F B C K A H) (s : Choices) {J T : Type} [Fintype J] [Fintype T]
    {g₀ g : ℝ} {β : ℂ}
    {ι : Type} (W₀ : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := Link (l*m)) (Tag := Site m ⊕ Link m)
      (Pr := Profiles l m (regular l V δ fine block tree r)))
    {z : ι → ℝ}
local notation "G" => geometry l V δ fine block tree r d
local notation "S" => regular l V δ fine block tree r
open KernelJets (Physical Exponent rawRate energy)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {u : E} [Fintype ι] {domain : Set (ι → ℝ)}
    {L P M R Y : ℝ} {γ : Type} {rat : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (X : E → ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := Link (l*m)) (Tag := Site m ⊕ Link m)
      (Pr := Profiles l m (regular l V δ fine block tree r)))

structure Input (domain : Set (ι → ℝ)) where
  held : domain → Config (l*m)
  predictor : domain → Config m
  suppressed : domain → Finset (Site (l*m))
  current : domain → E → Config m
  displacement : domain → E → Link (l*m) → Fin 3 → ℝ

variable (a₁ : Input (l := l) (m := m) (E := E) domain)

structure Moving (D W c t R : ℝ) (N : ℕ) (u : E) : Prop where
  fine_pos : 0 < D
  noise_pos : 0 < W
  broad_pos : 0 < c
  rate : 0 ≤ R
  exactValues : ∀ (z : domain) w, (X w).profile z.val =
    profile χ D W c t fine block (a₁.suppressed z) S (a₁.held z)
      (a₁.current z w) (a₁.predictor z) (a₁.displacement z w)
  noise : ∀ᶠ w in 𝓝 u, ∀ (z : domain) b, HeldChart.speed N w t R
    (fun y => four (a₁.current z y b * (a₁.predictor z b)⁻¹))
  links : ∀ᶠ w in 𝓝 u, ∀ (z : domain), ∀ e ∈ S, HeldChart.speed N w t R
    (fun y => a₁.displacement z y e)

def active (D W c t : ℝ) (z : domain) (w : E) : Prop :=
  Intact l V δ r D W c t fine block (a₁.suppressed z) S (a₁.held z)
    (a₁.current z w) (a₁.predictor z) (a₁.displacement z w)

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.Input
#print axioms XuGap.SeedJets.Moving
#print axioms XuGap.SeedJets.active
