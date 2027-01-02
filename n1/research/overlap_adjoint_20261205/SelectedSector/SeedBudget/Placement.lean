import SeedBudget.Uniform

/-! Geometric hypotheses at original labels. The separation test excludes the very same selected affine rows at every inner component. -/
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
variable {β : ℂ} {g₀ g r c t M σ : ℝ} {h f d a : ℕ}

structure Placement (R : Rates) : Prop where
  ball : volume Y
  incident : ∀ i, (G1.sites i).card ≤ R.anchors
  frozen : slots G1.frozen (fun i => {G1.fsite i}) R.frozen
  paired : slots Finset.univ G1.anchorsDe R.paired
  tags : slots Finset.univ G1.anchorsTag R.tags
  diameter : ∀ l x, x ∈ G1.anchors l → ∀ y, y ∈ G1.anchors l → dist x y ≤ 8*G1.r
  covered : ∀ l ∈ G1.frozen, ∃ s, G1.fsite l ∈ originalFullSeedHalo851 G1.sites G1.r s
  weights : ∀ i, 0 ≤ G1.w i
  sum : ∑ i, G1.w i = 1
  separated : ∀ i p, G1.selected i p = true → ∀ s y, y ∈ G1.sites s →
    2*G1.r < dist (G1.affine i p) y

variable {R : Rates}

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [Fintype A] [Fintype Pr] [DecidableEq C] in
theorem Placement.exclude (P : Placement G1 R)
    (o : originalFullSeedComponent851 G1.sites G1.r) (i : H) (p : A)
    (hin : actualInnerUnionMask G1.sites G1.r o (G1.affine i p) = true) :
    G1.selected i p = false := by
  obtain ⟨u,_,hx⟩ := (actualInnerUnionMem _ _ _ _).mp hin
  obtain ⟨s,_,y,hy,hd⟩ := (actualInnerMaskMem _ _ _ _).mp hx
  exact Bool.eq_false_iff.mpr (fun h => (P.separated i p h s y hy).not_ge hd)

structure Energy (R : Rates) (t : ℝ) (z : Z) (o : originalFullSeedComponent851 G1.sites G1.r) :
    Prop where
  inner : ∀ i u, u ∈ actualInnerOwnersOfFull G1.sites G1.r o →
    2*R.reserve*t^2*((actualInnerSeeds G1.sites G1.r u).card:ℝ) ≤
      rawOwnedEnergy (actualInnerMask G1.sites G1.r u) (G1.fine i) (G1.noise i)
        (G1.coarse i) (G1.compl i) (V1.rows z i)
  outer : ∀ i x, annulus G1.sites G1.r o x = true →
    -(G1.w i * loss R.outer G1.r R.decay t) ≤ siteEnergy G1 V1 z i x

structure Ancillary (R : Rates) (g₀ : ℝ) (z : Z) (o : originalFullSeedComponent851 G1.sites G1.r) :
    Prop where
  scale : ‖(V1.sg z)⁻¹‖ ≤ Real.exp (frozenLog R g₀)
  log : ∀ d ∈ generatedDetRows G1.sites G1.r o G1.anchorsDe, (V1.detLog z d).re ≤ R.ancillary
  tags : ∀ i ∈ generatedLikelihoodRows G1.sites G1.r o G1.anchorsTag,
    0 ≤ V1.likelihood z i ∧ V1.likelihood z i ≤ Real.exp R.ancillary

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.Placement
#print axioms XuGap.SeedBudget.Placement.exclude
#print axioms XuGap.SeedBudget.Energy
#print axioms XuGap.SeedBudget.Ancillary
