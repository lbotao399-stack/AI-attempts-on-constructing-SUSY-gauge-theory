import KernelJets.Rows
import KernelJets.Local

/-! The true compulsory roster including all required frozen factors is evaluated at every parameter. Only the smooth factors change. -/
namespace XuGap.KernelJets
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
variable (v : OwnerMotion G1 V N u β chart D) (hn : 1 ≤ N)

omit [Fintype Y] [DecidableEq ι] in
include v in
theorem mandatory_eq (z : chart) (w : E) :
    mandatory G1 (V w) β z.val =
      mandatory G1 (withoutProfiles (V u)) β z.val *
      ∏ l ∈ originalFullMandatoryAll851 G1.sites G1.r G1.kind G1.anchors, adjust G1 V u β l z.val w := by
  unfold mandatory
  simp_rw [adjust_eq G1 V v _ z w]
  rw [Finset.prod_mul_distrib,mul_right_comm]
  simp only [actualFrozenValue,withoutProfiles,v.frozen z.val z.property w]

omit [Fintype Y] [DecidableEq ι] in
include v hn in
theorem adjustment (l : PhysicalMandatory (F := F) (B := B) (C := C) (K0 := K)
    (De := De) (Tag := Tag) (Pr := Pr) G1.selected)
    (hl : l ∈ originalFullMandatoryAll851 G1.sites G1.r G1.kind G1.anchors) :
    Variation N u (expense N Complex.exp 0 * D) (fun _ => 1)
      (fun z : chart => adjust G1 V u β l z.val) := by
  have h := v.rate
  rcases l with l|i|i|i
  · exact (v.rows l hl).shift hn
  · exact (v.determinant i hl).shift hn
  · exact (fixed (K := N) (u := u) (P := fun _ => 1) (fun _ : chart => (1:ℂ))
      measurable_const (by simp)).increase (by unfold expense; positivity)
  · exact (v.profiles i hl).increase (le_mul_of_one_le_left h (expense_one _ _ _))

omit [Fintype Y] [DecidableEq ι] in
def ownerRate (N : ℕ) (D : ℝ) :=
  ((originalFullMandatoryAll851 G1.sites G1.r G1.kind G1.anchors).card : ℝ)*(expense N Complex.exp 0*D)

omit [Fintype Y] [DecidableEq ι] in
include v hn in
theorem all_adjustments :
    Variation N u (ownerRate G1 N D) (fun _ => 1)
      (fun (z : chart) w => ∏ l ∈ originalFullMandatoryAll851 G1.sites G1.r G1.kind G1.anchors, adjust G1 V u β l z.val w) := by
  have a := product (K := N) (u := u) (originalFullMandatoryAll851 G1.sites G1.r G1.kind G1.anchors)
    (fun _ => expense N Complex.exp 0 * D) (fun _ _ => 1)
    (fun l (z : chart) => adjust G1 V u β l z.val) (adjustment G1 V v hn)
  simpa only [Finset.sum_const,nsmul_eq_mul,Finset.prod_const_one,ownerRate] using a

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.mandatory_eq
#print axioms XuGap.KernelJets.adjustment
#print axioms XuGap.KernelJets.ownerRate
#print axioms XuGap.KernelJets.all_adjustments
