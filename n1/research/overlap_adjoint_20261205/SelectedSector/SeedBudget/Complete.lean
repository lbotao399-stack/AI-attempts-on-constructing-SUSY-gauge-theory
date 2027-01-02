import SeedBudget.Physical

/-! One actual reserve for every realized owner. No detached count or per-component multiple of the common price. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open GroupedPaths
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
  ActualInnerOwnerRefinement851 ActualCompulsoryOwnerFinal851
variable {Y Seed F B C K A H Fr De Tag Pr : Type}
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr] [DecidableEq C]
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    {Z : Type} (V1 : ActualOwnerValues (Z := Z) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {g₀ g r c t M σ : ℝ}
open KernelJets (mandatory withoutProfiles)
variable {ι : Type} (V : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
    {R : Rates} {z : ι → ℝ}
local instance sbOwnerSeedEq (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [Fintype A] [Fintype H]
    [Fintype De] [Fintype Tag] [Fintype Pr] [DecidableEq C] in
theorem price_exact (β : ℂ) (c t : ℝ) :
    ownerProduct G1 β c t = Real.exp (-β.re*c*t^2*(Fintype.card Seed:ℝ)/2) := by
  unfold ownerProduct
  trans Real.exp (-(β.re*c*t^2/2)*(Fintype.card Seed:ℝ))
  · rw [← actualOwnerProductPrice G1.sites G1.r]
    exact Finset.prod_congr rfl (fun i _ => congrArg Real.exp (by ring))
  congr 1
  ring

structure Supported (R : Rates) (g₀ t : ℝ) (z : ι → ℝ) : Prop where
  energy : ∀ o ∈ Finset.univ.image (originalFullSeedOwner851 G1.sites G1.r),
    Energy G1 V R t z o
  ancillary : ∀ o ∈ Finset.univ.image (originalFullSeedOwner851 G1.sites G1.r),
    Ancillary G1 V R g₀ z o

variable (P : Placement G1 R) (pay : Paid R g₀ g G1.r t β)
    (h : Supported G1 V R g₀ t z)

def supported_owners (p : Pr → ℂ) (hp : ∀ i ∈ originalFullMandatoryAll851 G1.sites G1.r G1.kindPr G1.anchorsPr, ‖p i‖ ≤ 1) :
    RealizedOwners G1 {V with profile := fun _ => p} β R.reserve t {z} where
  radius := zero_le_one.trans pay.radius
  diameter := P.diameter
  frozen := P.covered
  weights := P.weights
  sum := P.sum
  exclude o _ := P.exclude G1 o
  numeric o ho y hy := by
    obtain rfl := Set.mem_singleton_iff.mp hy
    classical
    refine numerics G1 V P pay (h.energy o ho) (h.ancillary o ho) p (fun l hl => hp l ?_)
    obtain ⟨i,_,hi⟩ := (originalFullMandatoryQueryMem851 _ _ _ _ _ _).mp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi⟩

include P pay h in
theorem bare_bound :
    ‖mandatory G1 (withoutProfiles V) β z‖ ≤ ownerProduct G1 β R.reserve t := by
  exact (supported_owners G1 V P pay h (fun _ => 1) (by simp)).bound G1 _ pay.real z rfl

include P pay h in
theorem bound (hp : ∀ i ∈ originalFullMandatoryAll851 G1.sites G1.r G1.kindPr G1.anchorsPr,
    ‖V.profile z i‖ ≤ 1) :
    ‖mandatory G1 V β z‖ ≤ ownerProduct G1 β R.reserve t := by
  exact (supported_owners G1 V P pay h (V.profile z) hp).bound G1 _ pay.real z rfl

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.price_exact
#print axioms XuGap.SeedBudget.Supported
#print axioms XuGap.SeedBudget.supported_owners
#print axioms XuGap.SeedBudget.bare_bound
#print axioms XuGap.SeedBudget.bound
