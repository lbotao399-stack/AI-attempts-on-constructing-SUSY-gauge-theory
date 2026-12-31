import ChargeLimit.WickEnergy
import ChargeLimit.FixedWick

/-! Eliminate the four-point interaction test from the hypotheses
of a supersymmetric sector. The two fixed profiles are used only
twice each, and no short-distance four-point limit is required. -/
noncomputable section
open Paper
namespace ChargeLimit.Ordered
open Physical Cells Wick
variable {T : QuantumTheory}

theorem fixed_witness (W : IsWightman T) (a : Supersymmetry T)
    (hi : Connected (kin W)) :
    FixedWitness (vacuumNumber (kin W)) (standard 11) (tile standard) :=
  fixed_of_not_free _ (not_paired_free W a hi)

theorem odd_witness (W : IsWightman T) (a : Supersymmetry T) (hi : Connected (kin W)) :
    OddWitness (vacuumNumber (kin W)) := (fixed_witness W a hi).odd

theorem interacting_iff_two (W : IsWightman T) (a : Supersymmetry T) :
    Interacting T ↔ RunningTwoPoint (vacuumNumber (kin W)) := by
  rw [interacting_iff (kin W)]
  exact ⟨And.left,fun h => ⟨h,odd_witness W a h.1⟩⟩

end ChargeLimit.Ordered
