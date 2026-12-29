import TheoryClaim
import TheoryReadout
import TheoryWeyl

/-!
# Conditional threshold theorem

The statement and proof use the very same T, vacuum and energy generator.
The separate readout theorem gives the calibrated one-vector test.
-/
namespace GoT.Physical

theorem sharp : Sharp := by
  intro T h
  obtain ⟨M⟩ := model_exists h
  obtain ⟨pos, _, _, _, _, spectrum, weak⟩ := calibrated h
  refine ⟨threshold T, pos, spectrum, ?_, ?_, ?_,
    fun v p n t => weak v ⟨p,n,t⟩, weyl h⟩
  · rw [threshold_eq h M]
    exact floor_le h M
  · rw [threshold_eq h M]
    exact strict_floor h M
  · rw [threshold_eq h M]
    exact fun _ => trial h M

#print axioms GoT.Physical.sharp
end GoT.Physical
