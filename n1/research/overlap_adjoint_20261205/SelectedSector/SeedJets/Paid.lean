import SeedJets.Motion

/-! The support supplier is invoked only for a nonzero compulsory product. Cutoff derivatives at its boundary are controlled by closure. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open GroupedPaths Filter Topology WickJets
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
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
    {D : ℝ}

open KernelJets

variable {γ : Type} {rat : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (v : OwnerMotion G1 V N u β chart D) (hn : 1 ≤ N)
    (m : MeasuredOwners (V u) chart rat score)
    {R : SeedBudget.Rates} {g₀ g : ℝ} (p : SeedBudget.Placement G1 R)
    (pay : SeedBudget.Paid R g₀ g G1.r t β)
    (hs : ∀ᶠ w in 𝓝 u, ∀ z : chart, mandatory G1 (V w) β z.val ≠ 0 →
      SeedBudget.Supported G1 (V w) R g₀ t z.val)

omit [DecidableEq ι] in
include v hn m p pay hs in
theorem paid :
    KernelJets.Variation N u (ownerRate G1 N D) (fun _ => ownerProduct G1 β R.reserve t)
      (fun (z : chart) w => mandatory G1 (V w) β z.val) := by
  refine support G1 V v hn m (fun _ => ownerProduct_nn G1) ?_
  filter_upwards [hs] with w hw z h
  exact SeedBudget.bare_bound G1 (V w) p pay (hw z h)

omit [DecidableEq ι] in
include v hn m p pay hs in
theorem marked (z : chart) (k : ℕ) (hk : k ≤ N) :
    ‖iteratedFDeriv ℝ k (fun w => mandatory G1 (V w) β z.val) u‖ ≤
      (ownerRate G1 N D*energy z.val)^k *
      Real.exp (-β.re*R.reserve*t^2*(Fintype.card Seed:ℝ)/2) := by
  rw [← SeedBudget.price_exact G1]
  exact ((paid G1 V v hn m p pay hs).atCenter z).2 k hk

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.paid
#print axioms XuGap.SeedJets.marked
