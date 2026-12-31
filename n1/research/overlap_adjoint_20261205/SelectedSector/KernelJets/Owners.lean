import KernelJets.Exponent
import GroupedPaths.MeasuredClip

/-! The physical owner estimate still applies when all profile factors are replaced by one on the certified support. No profile or likelihood is divided out. -/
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
local instance kjOwnerSeedEq (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}

def withoutProfiles : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr) :=
  { V1 with profile := fun _ _ => 1 }

def mandatory (β : ℂ) (z : ι → ℝ) : ℂ :=
  (∏ l ∈ originalFullMandatoryAll851 G1.sites G1.r G1.kind G1.anchors, actualMandatoryValue G1 V1 β l z) *
    ∏ l ∈ G1.frozen, actualFrozenValue V1 l z

def remove (o : RealizedOwners G1 V1 β c t chart) :
    RealizedOwners G1 (withoutProfiles V1) β c t chart where
  radius := o.radius
  diameter := o.diameter
  frozen := o.frozen
  weights := o.weights
  sum := o.sum
  exclude := o.exclude
  numeric l hl z hz :=
    { o.numeric l hl z hz with hfactor := fun _ _ => by simp [withoutProfiles] }

omit [Fintype Y] [Fintype ι] [DecidableEq ι] in
theorem mandatory_measured {γ : Type} {rat : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (h : MeasuredOwners V1 chart rat score) (β : ℂ) :
    Measurable (fun z : chart => mandatory G1 (withoutProfiles V1) β z.val) := by
  have m : MeasuredOwners (withoutProfiles V1) chart rat score :=
    { h with profile := fun _ => measurable_const }
  exact (Finset.measurable_fun_prod _ (fun l _ => m.mandatory G1 _ β l)).mul
    (Finset.measurable_fun_prod _ (fun _ _ => m.frozen.inv))

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.withoutProfiles
#print axioms XuGap.KernelJets.mandatory
#print axioms XuGap.KernelJets.remove
#print axioms XuGap.KernelJets.mandatory_measured
