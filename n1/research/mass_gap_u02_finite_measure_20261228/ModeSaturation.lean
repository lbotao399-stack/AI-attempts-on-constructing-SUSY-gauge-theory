import XuGap.PhysicalModes

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Exact massless source saturation in physical slots
-/

attribute [local instance] slot_nonzero

variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)

def seesModes {k : ℕ} (f : Fin k → r.slots → ℂ) :=
  ∀ z : r.slots → ℂ, r.actualD U *ᵥ z = 0 → (∀ j, z ⬝ᵥ f j = 0) → z = 0

variable (ha : gaugeDensity r.beta U ≠ 0)
include ha

theorem physical_detection {k : ℕ} (f : Fin k → r.slots → ℂ) :
    Detects (actualForm r U) (orderRows f) ↔ seesModes r U f := by
  constructor
  · intro h z hz hm
    apply (order_zero z).mp
    refine h _ ((actual_kernel r U ha _).mpr hz) ?_
    intro j
    exact (ordered_dot _ _).trans (hm j)
  · intro h z hz hm
    have hv : r.actualD U *ᵥ unsort _ z = 0 := by
      rw [← actual_kernel r U ha,orderRow_unsort]
      exact hz
    have t : unsort _ z = 0 := by
      apply h _ hv
      intro j
      rw [← ordered_dot,orderRow_unsort]
      exact hm j
    rw [← orderRow_unsort z,t]
    rfl

theorem physical_leading :
    Below (actualForm r U) (modeCount r U) ∧ Survives (actualForm r U) (modeCount r U) ∧
      Even (modeCount r U) ∧ modeCount r U ≤ slotCount r.geometry.n := by
  rw [← actual_count r U ha]
  exact leading_degree _ (skew_majorana r.beta U masslessTuning ha) (slot_even _)

theorem first_physical_source :
    ∃ f : Fin (modeCount r U) → r.slots → ℂ,
      fieldWord U masslessTuning (modeCount r U) f ≠ 0 := by
  obtain ⟨f,hf⟩ := (physical_leading r U ha).2.1
  let g := fun j => unsort _ (f j)
  refine ⟨g,?_⟩
  change orderedWord _ _ (actualForm r U) (orderRows g) ≠ 0
  rw [show orderRows g = f from funext fun j => orderRow_unsort _]
  exact hf

theorem necessary_modes {k : ℕ} (f : Fin k → r.slots → ℂ)
    (hf : fieldWord U masslessTuning k f ≠ 0) : modeCount r U ≤ k ∧ seesModes r U f := by
  refine ⟨le_of_not_gt (fun h => hf ((physical_leading r U ha).1 k h (orderRows f))),?_⟩
  exact (physical_detection r U ha f).mp
    (kernel_detected _ (skew_majorana r.beta U _ ha) _ hf)

theorem exact_saturation {k : ℕ} (f : Fin k → r.slots → ℂ) (hk : modeCount r U = k) :
    fieldWord U masslessTuning k f ≠ 0 ↔ seesModes r U f :=
  (saturation_iff _ (skew_majorana r.beta U _ ha) (orderRows f) (slot_even _)
    ((actual_count r U ha).trans hk)).trans (physical_detection r U ha f)

theorem saturated_coefficient {k : ℕ} (f g : Fin k → r.slots → ℂ) (hk : modeCount r U = k)
    (hf : seesModes r U f) :
    fieldWord U masslessTuning k g = fieldWord U masslessTuning k f *
      (pairing (actualForm r U) (orderRows f) (orderRows g)).det := by
  obtain ⟨b,_,e,_⟩ := physical_leading r U ha
  rw [hk] at b e
  exact saturated_det _ (skew_majorana r.beta U _ ha) (orderRows f) (orderRows g) b e
    ((exact_saturation r U ha f hk).mpr hf)

#print axioms XuGap.OriginalMeasure.physical_detection
#print axioms XuGap.OriginalMeasure.physical_leading
#print axioms XuGap.OriginalMeasure.first_physical_source
#print axioms XuGap.OriginalMeasure.necessary_modes
#print axioms XuGap.OriginalMeasure.exact_saturation
#print axioms XuGap.OriginalMeasure.saturated_coefficient

end XuGap.OriginalMeasure
