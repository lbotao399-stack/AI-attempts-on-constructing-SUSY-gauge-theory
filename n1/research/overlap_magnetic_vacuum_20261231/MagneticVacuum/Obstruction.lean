import MagneticVacuum.Blocks

/-! The finite intersection in the criterion cannot be replaced by separate recurrence. -/

noncomputable section

open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Xi
namespace MagneticVacuum
variable {P : Programme}

theorem separate_recurrence :
    ∃ F : ℕ → ℕ → Prop, (∀ i m, ∃ N ≥ m, F i N) ∧ ¬ Rectangles F := by
  refine ⟨fun i N => N.unpair.1 = i, ?_, ?_⟩
  · intro i m
    exact ⟨Nat.pair i m, Nat.right_le_pair _ _, by simp only [Nat.unpair_pair]⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨N, _, joint⟩ := h 1 0
    exact (hp (Nat.zero_lt_one)).ne ((joint 0 (Nat.zero_le _)).symm.trans (joint 1 le_rfl))

theorem sparse_recurrence :
    ∃ F : ℕ → ℕ → Prop, Rectangles F ∧
      ¬ (∀ᶠ i in atTop, ∀ᶠ N in atTop, F i N) := by
  refine ⟨fun i _ => i % 2 = 0, ?_, ?_⟩
  · refine ⟨fun j => 2*j, fun _ _ h => by dsimp; omega, fun k m => ?_⟩
    exact ⟨m, le_rfl, fun j _ => Nat.mul_mod_right _ _⟩
  · intro h
    obtain ⟨i₀, h₀⟩ := eventually_atTop.1 h
    obtain ⟨N, hN⟩ := (h₀ (2*i₀+1) (by omega)).exists
    change (2*i₀+1) % 2 = 0 at hN
    omega

end MagneticVacuum

#print axioms MagneticVacuum.separate_recurrence
#print axioms MagneticVacuum.sparse_recurrence
