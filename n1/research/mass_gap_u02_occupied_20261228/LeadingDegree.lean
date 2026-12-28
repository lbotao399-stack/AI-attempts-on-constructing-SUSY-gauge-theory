import XuGap.LeadingContact
import XuGap.ModeSaturation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Exact leading coefficient of the centered source

The raw test and the centered test have the same first possible
degree. Its nonvanishing criterion tests injectivity on the
actual zero modes. Its value carries the same determinant.
-/

variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (ha : gaugeDensity r.beta U ≠ 0) {k : ℕ}

theorem phase_bare (f : Fin k → r.slots → ℂ) :
    bareSource U (blade f) = (-Complex.I)^k * fieldWord U masslessTuning k f := by
  rw [bareSource,LinearMap.comp_apply,tilt_blade,map_smul,smul_eq_mul,original,field_read]

include ha

theorem below_bare : SilentBelow (modeCount r U) (bareSource U) := by
  intro j t f
  have d : fieldWord U masslessTuning j f = 0 :=
    (physical_leading r U ha).1 j t (orderRows f)
  rw [phase_bare r,d,mul_zero]

theorem below_centered : SilentBelow (modeCount r U) (centeredSource U) :=
  (inverse_leading _).silence (below_bare r U ha)

theorem leading_same (f : Fin k → r.slots → ℂ) (h : k ≤ modeCount r U) :
    centeredSource U (blade f) = bareSource U (blade f) :=
  inverse_leading _ _ _ (below_bare r U ha) k h f

theorem leading_exact (f : Fin k → r.slots → ℂ) (h : modeCount r U = k) :
    centeredSource U (blade f) ≠ 0 ↔ seesModes r U f := by
  rw [leading_same r U ha _ h.ge,phase_bare r,← exact_saturation r U ha f h]
  exact ⟨fun t h0 => t (by rw [h0,mul_zero]), fun t => mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) t⟩

theorem leading_exists :
    ∃ f : Fin (modeCount r U) → r.slots → ℂ, centeredSource U (blade f) ≠ 0 := by
  obtain ⟨f,hf⟩ := first_physical_source r U ha
  exact ⟨f,(leading_exact r U ha f rfl).mpr ((exact_saturation r U ha f rfl).mp hf)⟩

theorem leading_determinant (f g : Fin k → r.slots → ℂ)
    (h : modeCount r U = k) (t : seesModes r U f) :
    centeredSource U (blade g) = centeredSource U (blade f) *
      (XuGap.OriginalMeasure.pairing (actualForm r U) (orderRows f) (orderRows g)).det := by
  rw [leading_same r U ha _ h.ge,leading_same r U ha _ h.ge,phase_bare r,phase_bare r,
    saturated_coefficient r U ha f g h t,mul_assoc]

#print axioms XuGap.OriginalMeasure.Occupied.phase_bare
#print axioms XuGap.OriginalMeasure.Occupied.below_bare
#print axioms XuGap.OriginalMeasure.Occupied.below_centered
#print axioms XuGap.OriginalMeasure.Occupied.leading_same
#print axioms XuGap.OriginalMeasure.Occupied.leading_exact
#print axioms XuGap.OriginalMeasure.Occupied.leading_exists
#print axioms XuGap.OriginalMeasure.Occupied.leading_determinant

end XuGap.OriginalMeasure.Occupied
