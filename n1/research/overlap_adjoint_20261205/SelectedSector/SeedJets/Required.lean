import SeedJets.Profiles

/-! Every original compulsory profile must survive whenever the full product does. The assertion concerns the generated roster with every anchor retained. -/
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

omit [Fintype Y] [DecidableEq ι] [Fintype ι] in
theorem required {z : ι → ℝ} (h : mandatory G1 V1 β z ≠ 0)
    (i : Pr) (hi : i ∈ originalFullMandatoryAll851 G1.sites G1.r G1.kindPr G1.anchorsPr) :
    V1.profile z i ≠ 0 := by
  classical
  have e : Sum.inr (.inr (.inr i)) ∈
      originalFullMandatoryAll851 G1.sites G1.r G1.kind G1.anchors := by
    obtain ⟨s,hs⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,hs⟩
  exact Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul h) _ e

omit [Fintype Y] [Fintype F] [Fintype B] [Fintype C] [Fintype K] [Fintype A] [Fintype H]
    [Fintype De] [Fintype Tag] [DecidableEq C] in
theorem queried (i : Pr) :
    i ∈ originalFullMandatoryAll851 G1.sites G1.r G1.kindPr G1.anchorsPr ↔
      ∃ x ∈ G1.anchorsPr i, ∃ s, ∃ y ∈ G1.sites s, dist x y ≤ (G1.kindPr i).radius*G1.r := by
  classical
  constructor
  · intro e
    obtain ⟨s,x,hx,y,hy,h⟩ := (Finset.mem_filter.mp e).2
    exact ⟨x,hx,s,y,hy,h⟩
  rintro ⟨x,hx,s,y,hy,h⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,x,hx,y,hy,h⟩

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.required
#print axioms XuGap.SeedJets.queried
