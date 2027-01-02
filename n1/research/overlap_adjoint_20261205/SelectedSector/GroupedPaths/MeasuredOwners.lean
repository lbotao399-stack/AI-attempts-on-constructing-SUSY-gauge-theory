import GroupedPaths.MeasuredFamily

/-! Only scalar readings on the actual chart enter the measurability argument. The same owner masks the physical affine current and its compulsory mean. -/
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

variable {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}

structure MeasuredOwners (chart : Set (ι → ℝ)) (ratio : γ → (ι → ℝ) → ℂ)
    (score : (ι → ℝ) → ℂ) : Prop where
  domain : MeasurableSet chart
  rows : ∀ h p, Measurable (fun z : chart => rawValue (V1.rows z.val h) p)
  current : ∀ h p, Measurable (fun z : chart => V1.cur z.val h p)
  mean : ∀ h p, Measurable (fun z : chart => V1.mean z.val h p)
  det : ∀ i, Measurable (fun z : chart => V1.detLog z.val i)
  like : ∀ i, Measurable (fun z : chart => V1.likelihood z.val i)
  profile : ∀ i, Measurable (fun z : chart => V1.profile z.val i)
  frozen : Measurable (fun z : chart => V1.sg z.val)
  ratios : ∀ i, Measurable (fun z : chart => ratio i z.val)
  mark : Measurable (fun z : chart => score z.val)

variable (d : MeasuredOwners V1 chart ratio score)

include d in
omit [PseudoMetricSpace Y] [Fintype Y] [Fintype ι] [DecidableEq ι] [Fintype γ] [Fintype Seed] [Fintype H] [Fintype A]
    [Fintype De] [Fintype Tag] [Fintype Pr] in
theorem MeasuredOwners.energy (l : EnergyRow H F B C K A) :
    Measurable (fun z : chart => energyValue (V1.rows z.val) G1.w G1.selected
      (V1.cur z.val) (V1.mean z.val) l) := by
  rcases l with ⟨h,p|p|p⟩
  · exact measurable_const.mul (d.rows h p)
  · simp only [energyValue]
    by_cases e : G1.selected h p = true
    · simp only [if_pos e]
      exact ((d.current h p).pow_const _).neg.div_const _
    · simp only [if_neg e]
      exact measurable_const
  · simp only [energyValue]
    by_cases e : G1.selected h p = true
    · simp only [if_pos e]
      exact ((d.mean h p).pow_const _).div_const _
    · simp only [if_neg e]
      exact measurable_const

include d in
omit [PseudoMetricSpace Y] [Fintype Y] [Fintype ι] [DecidableEq ι] [Fintype γ] [Fintype Seed] [Fintype H] [Fintype A]
    [Fintype De] [Fintype Tag] [Fintype Pr] in
theorem MeasuredOwners.mandatory (β : ℂ) (l : PhysicalMandatory (F := F) (B := B)
    (C := C) (K0 := K) (De := De) (Tag := Tag) (Pr := Pr) G1.selected) :
    Measurable (fun z : chart => actualMandatoryValue G1 V1 β l z.val) := by
  rcases l with l | l | l | l
  · exact Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (d.energy G1 V1 l.val)))
  · exact Complex.continuous_exp.measurable.comp (d.det l)
  · exact Complex.continuous_ofReal.measurable.comp (d.like l)
  · exact d.profile l

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.MeasuredOwners
#print axioms XuGap.GroupedPaths.MeasuredOwners.energy
#print axioms XuGap.GroupedPaths.MeasuredOwners.mandatory
