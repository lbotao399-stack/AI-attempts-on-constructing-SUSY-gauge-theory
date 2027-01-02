import SeedJets.Shift

/-! The reverse transport acts on each original live label exactly once. The hard tag law is held at its actual value, including zero. -/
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

def reverse (u : E) (β : ℂ) (l : PhysicalMandatory (F := F) (B := B) (C := C) (K0 := K)
    (De := De) (Tag := Tag) (Pr := Pr) G1.selected) (z : ι → ℝ) (w : E) : ℂ :=
  Sum.elim (fun k => Complex.exp (energyLog G1 V β k z u - energyLog G1 V β k z w))
    (Sum.elim (fun i => Complex.exp ((V u).detLog z i - (V w).detLog z i)) (fun _ => 1)) l

def returned (u : E) (β : ℂ) (z : ι → ℝ) (w : E) : ℂ :=
  ∏ l ∈ originalFullMandatoryAll851 G1.sites G1.r G1.kind G1.anchors, reverse G1 V u β l z w

omit [Fintype Y] [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem center (u : E) (β : ℂ) (z : ι → ℝ) : returned G1 V u β z u = 1 := by
  apply Finset.prod_eq_one
  rintro (l|d|i|p) _ <;> simp [reverse]

variable (v : OwnerMotion G1 V N u β chart D)

omit [Fintype Y] [DecidableEq ι] in
include v in
theorem transport (l : PhysicalMandatory (F := F) (B := B) (C := C) (K0 := K)
    (De := De) (Tag := Tag) (Pr := Pr) G1.selected) (z : chart) (w : E) :
    actualMandatoryValue G1 (withoutProfiles (V u)) β l z.val =
      actualMandatoryValue G1 (withoutProfiles (V w)) β l z.val * reverse G1 V u β l z.val w := by
  rcases l with k|i|i|i
  · change Complex.exp (energyLog G1 V β k z.val u) =
      Complex.exp (energyLog G1 V β k z.val w) *
        Complex.exp (energyLog G1 V β k z.val u - energyLog G1 V β k z.val w)
    rw [Complex.exp_sub,mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  · change Complex.exp ((V u).detLog z.val i) = Complex.exp ((V w).detLog z.val i) *
      Complex.exp ((V u).detLog z.val i - (V w).detLog z.val i)
    rw [Complex.exp_sub,mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  · change ((V u).likelihood z.val i:ℂ) = ((V w).likelihood z.val i:ℂ) * 1
    rw [v.likelihood _ z.property w i,mul_one]
  exact (one_mul _).symm

omit [Fintype Y] [DecidableEq ι] in
include v in
theorem recover (z : chart) (w : E) :
    mandatory G1 (withoutProfiles (V u)) β z.val =
      mandatory G1 (withoutProfiles (V w)) β z.val * returned G1 V u β z.val w := by
  unfold mandatory returned
  simp_rw [transport G1 V v _ z w]
  rw [Finset.prod_mul_distrib,mul_right_comm]
  simp only [actualFrozenValue,withoutProfiles,v.frozen z.val z.property w]

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.reverse
#print axioms XuGap.SeedJets.returned
#print axioms XuGap.SeedJets.center
#print axioms XuGap.SeedJets.transport
#print axioms XuGap.SeedJets.recover
