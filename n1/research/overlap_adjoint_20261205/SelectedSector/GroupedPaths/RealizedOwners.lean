import GroupedPaths.ChartPayload

/-! Only realized original owners and points of the selected chart need the numerical physical input. The original seed count pays each recovered owner once. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal
variable {Y Seed F B C K A H Fr De Tag Pr Out : Type}
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr]
    [DecidableEq C] [Fintype Out]
    {γ ι κ χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
local instance (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}

def ownerProduct (β : ℂ) (c t : ℝ) : ℝ :=
  ∏ owner ∈ Finset.univ.image (originalFullSeedOwner851 G1.sites G1.r),
    Real.exp (-β.re*c*t^2*(nativeOwnerCount G1.sites G1.r owner : ℝ)/2)

structure RealizedOwners (β : ℂ) (c t : ℝ) (chart : Set (ι → ℝ)) where
  radius : 0 ≤ G1.r
  diameter : ∀ l x, x ∈ G1.anchors l → ∀ y, y ∈ G1.anchors l → dist x y ≤ 8*G1.r
  frozen : ∀ l ∈ G1.frozen, ∃ s, G1.fsite l ∈ originalFullSeedHalo851 G1.sites G1.r s
  weights : ∀ h, 0 ≤ G1.w h
  sum : ∑ h, G1.w h = 1
  exclude : ∀ owner ∈ Finset.univ.image (originalFullSeedOwner851 G1.sites G1.r),
    ∀ h p, actualInnerUnionMask G1.sites G1.r owner (G1.affine h p) = true →
      G1.selected h p = false
  numeric : ∀ owner ∈ Finset.univ.image (originalFullSeedOwner851 G1.sites G1.r), ∀ z ∈ chart,
    GeneratedOwnerNumerics G1.sites G1.r owner G1.fine G1.noise G1.coarse G1.compl G1.affine
      (V1.rows z) G1.w G1.selected (V1.cur z) (V1.mean z) β G1.frozen G1.fsite (V1.sg z)
      G1.anchorsDe G1.anchorsTag G1.anchorsPr G1.kindPr (V1.detLog z) (V1.likelihood z) (V1.profile z) c t

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [Fintype A] [Fintype H]
    [Fintype De] [Fintype Tag] [Fintype Pr] [DecidableEq C] in
theorem ownerProduct_nn : 0 ≤ ownerProduct G1 β c t :=
  Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)

omit [DecidableEq ι] [Fintype ι] in
theorem RealizedOwners.bound (o : RealizedOwners G1 V1 β c t chart) (hβ : 0 < β.re)
    (z : ι → ℝ) (hz : z ∈ chart) :
    ‖(∏ l ∈ originalFullMandatoryAll851 G1.sites G1.r G1.kind G1.anchors,
        actualMandatoryValue G1 V1 β l z) * (∏ l ∈ G1.frozen, actualFrozenValue V1 l z)‖ ≤
      ownerProduct G1 β c t := by
  classical
  rw [← originalFullMandatoryGeneratorProduct851 G1.sites G1.r o.radius G1.kind G1.anchors
      o.diameter (fun l => actualMandatoryValue G1 V1 β l z),
    ← originalFullFrozenGeneratorProduct851 G1.sites G1.r G1.frozen G1.fsite o.frozen
      (fun l => actualFrozenValue V1 l z), ← Finset.prod_mul_distrib, norm_prod]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro owner hl
  exact (o.numeric owner hl z hz).bound o.radius hβ.le o.weights o.sum (o.exclude owner hl)

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.ownerProduct
#print axioms XuGap.GroupedPaths.RealizedOwners
#print axioms XuGap.GroupedPaths.ownerProduct_nn
#print axioms XuGap.GroupedPaths.RealizedOwners.bound
