import SeedBudget.Complete

/-! Support-only price in the source threshold t/g, with the lower effective real part explicit. Zero mandatory products require no energy premise. -/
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

omit [Fintype H] [Fintype F] [Fintype B] [Fintype C] [Fintype K] [Fintype A] [DecidableEq C] in
theorem physical_price :
    ownerProduct G β s.reserve t =
      Real.exp (-β.re*s.reserve*t^2*(fine.card + (block.card + ((bad V δ).card:ℝ)))/2) := by
  rw [price_exact,seed_count]
  push_cast
  rfl

theorem effective {p : Comparison} (b : Band p g₀ g r t β) (n : ℝ) (hn : 0 ≤ n) :
    Real.exp (-β.re*s.reserve*t^2*n/2) ≤ Real.exp (-p.δ*s.reserve*(t/g)^2*n/2) := by
  have hg := b.coupling
  have h := mul_le_mul_of_nonneg_right b.real
    (show 0 ≤ s.reserve*(t/g)^2*n/2 by have := s.reserve_pos; positivity)
  apply Real.exp_le_exp.mpr
  rw [show β.re*g^2*(s.reserve*(t/g)^2*n/2) = β.re*s.reserve*t^2*n/2 by field_simp] at h
  linarith only [h]

omit [Fintype H] in
theorem supported (pay : Paid (rates l s J T) g₀ g r t β) (hβ : ‖β*(g:ℂ)^2‖ ≤ s.D)
    (z : ι → ℝ) (a : ReadAt W s J T β z)
    (he : ∀ o, Energy G W (rates l s J T) t z o) :
    Supported G W (rates l s J T) g₀ t z where
  energy o _ := he o
  ancillary o _ := receipts d s W pay hβ z a o

theorem product (near : Near l V δ fine block tree r d)
    (pay : Paid (rates l s J T) g₀ g r t β) (hβ : ‖β*(g:ℂ)^2‖ ≤ s.D) (z : ι → ℝ)
    (realized : mandatory G W β z ≠ 0 → Nonempty (ReadAt W s J T β z) ∧
      (∀ o, Energy G W (rates l s J T) t z o) ∧
      ∀ i ∈ originalFullMandatoryAll851 (G).sites (G).r (G).kindPr (G).anchorsPr, ‖W.profile z i‖ ≤ 1) :
    ‖mandatory G W β z‖ ≤ ownerProduct G β s.reserve t := by
  by_cases e : mandatory G W β z = 0
  · rw [e,norm_zero]
    exact ownerProduct_nn G
  obtain ⟨⟨a⟩,he,hp⟩ := realized e
  have h := supported d s W pay hβ z a he
  have q := placed d s J T pay.radius near
  exact bound G W q pay h hp

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.physical_price
#print axioms XuGap.SeedBudget.effective
#print axioms XuGap.SeedBudget.supported
#print axioms XuGap.SeedBudget.product
