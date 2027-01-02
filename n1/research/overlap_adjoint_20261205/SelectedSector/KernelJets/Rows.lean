import KernelJets.Owners

/-! Changes in the actual mandatory factors. The likelihood, frozen normalizer and every hard test are held. Both selected affine halves remain in the exponent. -/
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

def energyLog (β : ℂ) (l : LiveEnergy (F := F) (B := B) (C := C) (K := K) G1.selected) (z : ι → ℝ) (w : E) : ℂ :=
  -β * (energyValue ((V w).rows z) G1.w G1.selected ((V w).cur z) ((V w).mean z) l.val : ℂ)

def adjust (u : E) (β : ℂ) (l : PhysicalMandatory (F := F) (B := B) (C := C) (K0 := K)
    (De := De) (Tag := Tag) (Pr := Pr) G1.selected)
    (z : ι → ℝ) (w : E) : ℂ :=
  Sum.elim (fun l => Complex.exp (energyLog G1 V β l z w - energyLog G1 V β l z u))
    (Sum.elim (fun i => Complex.exp ((V w).detLog z i - (V u).detLog z i))
      (Sum.elim (fun _ => 1) ((V w).profile z))) l

structure OwnerMotion (N : ℕ) (u : E) (β : ℂ) (chart : Set (ι → ℝ)) (D : ℝ) : Prop where
  rate : 0 ≤ D
  frozen : ∀ z ∈ chart, ∀ w, (V w).sg z = (V u).sg z
  likelihood : ∀ z ∈ chart, ∀ w i, (V w).likelihood z i = (V u).likelihood z i
  rows : ∀ l, Sum.inl l ∈ originalFullMandatoryAll851 G1.sites G1.r G1.kind G1.anchors →
    Exponent N u D (fun z : chart => energyLog G1 V β l z.val)
  determinant : ∀ i, Sum.inr (.inl i) ∈ originalFullMandatoryAll851 G1.sites G1.r G1.kind G1.anchors →
    Exponent N u D (fun (z : chart) w => (V w).detLog z.val i)
  profiles : ∀ i, Sum.inr (.inr (.inr i)) ∈ originalFullMandatoryAll851 G1.sites G1.r G1.kind G1.anchors →
    Variation N u D (fun _ => 1) (fun (z : chart) w => (V w).profile z.val i)

variable (v : OwnerMotion G1 V N u β chart D)

omit [Fintype Y] [DecidableEq ι] in
include v in
theorem adjust_eq (l : PhysicalMandatory (F := F) (B := B) (C := C) (K0 := K)
    (De := De) (Tag := Tag) (Pr := Pr) G1.selected) (z : chart) (w : E) :
    actualMandatoryValue G1 (V w) β l z.val =
      actualMandatoryValue G1 (withoutProfiles (V u)) β l z.val * adjust G1 V u β l z.val w := by
  rcases l with l|i|i|i
  · change Complex.exp (energyLog G1 V β l z.val w) =
      Complex.exp (energyLog G1 V β l z.val u) *
        Complex.exp (energyLog G1 V β l z.val w - energyLog G1 V β l z.val u)
    rw [Complex.exp_sub,mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  · change Complex.exp ((V w).detLog z.val i) = Complex.exp ((V u).detLog z.val i) *
      Complex.exp ((V w).detLog z.val i - (V u).detLog z.val i)
    rw [Complex.exp_sub,mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  · change ((V w).likelihood z.val i:ℂ) = ((V u).likelihood z.val i:ℂ) * 1
    rw [v.likelihood _ z.property,mul_one]
  · exact (one_mul _).symm

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.energyLog
#print axioms XuGap.KernelJets.adjust
#print axioms XuGap.KernelJets.OwnerMotion
#print axioms XuGap.KernelJets.adjust_eq
