import GeneratedRatios.Wick

/-! Scalar measurability at the clipping and zero-radius tests, including both actual transported masks. -/
namespace XuGap.GeneratedRatios
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix ActualSixPhysicalRows851 ActualEnergyOccurrence851
variable {Z F B C K : Type} [MeasurableSpace Z] {D : Z → Rows F B C K}

theorem clip {c b t r : Z → ℝ} (hc : Measurable c) (hb : Measurable b)
    (ht : Measurable t) (hr : Measurable r) :
    Measurable (fun z => ActualSixPhysicalRows851.clipped (c z) (b z) (t z) (r z)) := by
  unfold ActualSixPhysicalRows851.clipped
  exact Measurable.ite (measurableSet_le hr ht) (by fun_prop) (by fun_prop)

theorem radial {t r : Z → ℝ} (ht : Measurable t) (hr : Measurable r) :
    Measurable (fun z => clamp (t z) (r z)) := by
  unfold clamp
  exact Measurable.ite (measurableSet_eq_fun hr measurable_const) measurable_const
    (measurable_const.min (ht.div hr))

structure Inputs (D : Z → Rows F B C K) : Prop where
  cd : Measurable fun z => (D z).cd
  bf : Measurable fun z => (D z).bf
  t : Measurable fun z => (D z).t
  κ : Measurable fun z => (D z).κ
  cdc : Measurable fun z => (D z).cdc
  bc : Measurable fun z => (D z).bc
  tc : Measurable fun z => (D z).tc
  r : ∀ i, Measurable fun z => (D z).r i
  n : ∀ i, Measurable fun z => (D z).n i
  rc : ∀ i, Measurable fun z => (D z).rc i
  mask : ∀ i, MeasurableSet {z | (D z).mask i = true}
  maskc : ∀ i, MeasurableSet {z | (D z).maskc i = true}
  fine : ∀ i, Measurable fun z => (D z).fine i
  noise : ∀ i, Measurable fun z => (D z).noise i
  coarse : ∀ i, Measurable fun z => (D z).coarse i
  M : ∀ i j, Measurable fun z => (D z).M i j
  N : ∀ i j, Measurable fun z => (D z).N i j

theorem Inputs.carry (p : Inputs D) (i : CC C) : Measurable fun z => carry (D z) i := by
  unfold ActualSixPhysicalRows851.carry coarseCarry
  by_cases h : i.2.1 = 0
  · simp only [h,if_true]
    exact (radial p.tc (p.rc i.1)).mul (p.coarse i)
  simp only [if_neg h]
  exact Measurable.ite (p.maskc i.1) (p.coarse i) measurable_const

end
end XuGap.GeneratedRatios
#print axioms XuGap.GeneratedRatios.clip
#print axioms XuGap.GeneratedRatios.radial
#print axioms XuGap.GeneratedRatios.Inputs
#print axioms XuGap.GeneratedRatios.Inputs.carry
