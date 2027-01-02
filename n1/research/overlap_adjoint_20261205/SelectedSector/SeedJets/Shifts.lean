import SeedJets.Return

/-! Reverse variation under the unchanged compulsory rate, with unit likelihood and profile shifts. -/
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

variable (v : OwnerMotion G1 V N u β chart D) (hn : 1 ≤ N)

omit [Fintype Y] [DecidableEq ι] in
include v hn in
theorem reverse_shift (l : PhysicalMandatory (F := F) (B := B) (C := C) (K0 := K)
    (De := De) (Tag := Tag) (Pr := Pr) G1.selected)
    (hl : l ∈ originalFullMandatoryAll851 G1.sites G1.r G1.kind G1.anchors) :
    KernelJets.Variation N u (expense N Complex.exp 0 * D) (fun _ => 1)
      (fun z : chart => reverse G1 V u β l z.val) := by
  have h := v.rate
  rcases l with l|i|i
  · exact shift (v.rows l hl) hn
  · exact shift (v.determinant i hl) hn
  exact (KernelJets.fixed (K := N) (u := u) (P := fun _ => 1) (fun _ : chart => (1:ℂ))
    measurable_const (by simp)).increase (by unfold expense; positivity)

omit [Fintype Y] [DecidableEq ι] in
include v hn in
theorem back :
    KernelJets.Variation N u (ownerRate G1 N D) (fun _ => 1)
      (fun (z : chart) w => returned G1 V u β z.val w) := by
  have a := KernelJets.product (K := N) (u := u)
    (originalFullMandatoryAll851 G1.sites G1.r G1.kind G1.anchors)
    (fun _ => expense N Complex.exp 0 * D) (fun _ _ => 1)
    (fun l (z : chart) => reverse G1 V u β l z.val) (reverse_shift G1 V v hn)
  simpa only [Finset.sum_const,nsmul_eq_mul,Finset.prod_const_one,ownerRate,returned] using a

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.reverse_shift
#print axioms XuGap.SeedJets.back
