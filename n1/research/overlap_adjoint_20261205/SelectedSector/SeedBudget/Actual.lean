import SeedBudget.Product

/-! The November (11.5) bound with the three typed counts, the physical ratio t/g and the uniform effective real part. Energy inputs are needed only where the full product survives. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
open ActualNativeFaceSelectorBall851 (nativeSupDist)
open AxialCopies (bad incident cell center)
open PatchGap (Plaquette)
open PhysicalWindows (liveLinks)
open NativeSchwartz
variable {l m : ℕ} [NeZero l] [NeZero m] {V : Config m} {δ r t : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}
    {tree : Finset (Link (l*m))}
open ActualGeneratedComponentIntegrated851 ActualEnergyOccurrence851 ActualSelectedEnergyRoster851
open ActualGeneratedMandatorySplit851
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := torus m
variable {F B C K A H : Type} [Fintype H]
variable (d : Anchors m F B C K A H) (s : Choices) {J T : Type} [Fintype J] [Fintype T]
variable {Z : Type} (V1 : ActualOwnerValues (Z := Z) (F := F) (B := B) (C := C) (K := K)
    (A := A) (H := H) (De := Link (l*m)) (Tag := Site m ⊕ Link m)
    (Pr := Profiles l m (regular l V δ fine block tree r)))
    {g₀ g : ℝ} {β : ℂ}
open PhysicalWindows (Coordinate)
open GroupedPaths
open KernelJets (mandatory withoutProfiles)
variable [Fintype F] [Fintype B] [Fintype C] [Fintype K] [Fintype A] [DecidableEq C]
    {ι : Type} (W : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := Link (l*m)) (Tag := Site m ⊕ Link m)
      (Pr := Profiles l m (regular l V δ fine block tree r)))
local notation "G" => geometry l V δ fine block tree r d

open Filter Topology

theorem actual {p : Comparison} (near : Near l V δ fine block tree r d)
    (b : Band p g₀ g r t β) (pay : Paid (rates l s J T) g₀ g r t β)
    (hβ : ‖β*(g:ℂ)^2‖ ≤ s.D) (z : ι → ℝ)
    (realized : mandatory G W β z ≠ 0 → Nonempty (ReadAt W s J T β z) ∧
      (∀ o, Energy G W (rates l s J T) t z o) ∧
      ∀ i ∈ originalFullMandatoryAll851 (G).sites (G).r (G).kindPr (G).anchorsPr,
        ‖W.profile z i‖ ≤ 1) :
    ‖mandatory G W β z‖ ≤ Real.exp (-p.δ*s.reserve*(t/g)^2*
      (fine.card + (block.card + ((bad V δ).card:ℝ)))/2) := by
  have h := product d s W near pay hβ z realized
  rw [physical_price] at h
  exact h.trans (effective s b _ (by positivity))

theorem delay (p : Comparison) (l : ℕ) (s : Choices) (J T : Type) [Fintype J] [Fintype T] :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      Paid (rates l s J T) g₀ g r t β :=
  uniform p _

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.actual
#print axioms XuGap.SeedBudget.delay
