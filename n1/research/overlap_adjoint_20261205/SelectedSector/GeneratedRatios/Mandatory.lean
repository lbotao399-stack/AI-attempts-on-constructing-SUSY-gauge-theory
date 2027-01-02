import GeneratedRatios.Energy

/-! Measurability of the generated physical factors from their primitive observations. -/
namespace XuGap.GeneratedRatios
noncomputable section
open scoped BigOperators

open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851
open ActualGeneratedMandatorySplit851 ActualWickPhysicalKey851 ActualWickGeneratedBase851
open ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
open ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal
variable {Y Seed F B C K A H Fr De Tag Pr Z : Type} [MeasurableSpace Z]
  (G : ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K)
    (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
  (V : ActualOwnerValues (Z:=Z) (F:=F) (B:=B) (C:=C) (K:=K)
    (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))

structure Observations (V : ActualOwnerValues (Z:=Z) (F:=F) (B:=B) (C:=C) (K:=K)
    (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr)) : Prop where
  rows : ∀ h, Inputs (fun z => V.rows z h)
  cur : ∀ h i, Measurable fun z => V.cur z h i
  mean : ∀ h i, Measurable fun z => V.mean z h i
  sg : Measurable V.sg
  det : ∀ d, Measurable fun z => V.detLog z d
  likelihood : ∀ i, Measurable fun z => V.likelihood z i
  profile : ∀ i, Measurable fun z => V.profile z i

variable [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C]

theorem mandatory (p : Observations V) (β : ℂ)
    (i : PhysicalMandatory (F:=F) (B:=B) (C:=C) (K0:=K) (De:=De) (Tag:=Tag) (Pr:=Pr) G.selected) :
    Measurable (actualMandatoryValue G V β i) := by
  rcases i with l | d | a | b
  · have h := energy V.rows G.w G.selected V.cur V.mean p.rows p.cur p.mean l.val
    exact Complex.continuous_exp.measurable.comp
      ((measurable_const (a := -β)).mul (Complex.continuous_ofReal.measurable.comp h))
  · exact Complex.continuous_exp.measurable.comp (p.det d)
  · exact Complex.continuous_ofReal.measurable.comp (p.likelihood a)
  exact p.profile b

end
end XuGap.GeneratedRatios
#print axioms XuGap.GeneratedRatios.Observations
#print axioms XuGap.GeneratedRatios.mandatory
