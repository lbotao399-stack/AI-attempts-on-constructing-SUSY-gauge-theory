import TargetBareDifferences.Wiring

/-! Exact compatibility with the original reversed-link convention, including the time flip. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

open Classical
variable {M : Mat}

theorem rotated_range (g : Frame M) (e : Edge) :
    moved g e ∈ Set.range middle ↔ e ∈ Set.range middle := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨d,rfl⟩ := edge_onto g f
    exact ⟨d, edge_inj g ((move_middle g d).trans h)⟩
  · rintro ⟨f,rfl⟩
    exact ⟨_, (move_middle g f).symm⟩

theorem rotated_light (g : Frame M) (opt : Option Point) (e : Edge) :
    light (opt.map (M *ᵥ ·)) (moved g e) ↔ light opt e := by
  cases opt with
  | none => simp [light]
  | some t =>
    have a (z : Point) (b : Edge) : light (some z) b ↔ incident (hub z) b := by
      simp [light]
    rw [Option.map_some, a, a, ← move_hub, moved_incident g]

theorem fill_pull (g : Frame M) {U V : Links} (h : PulledBack M U V)
    (opt : Option Point) :
    PulledBack M (fill (opt.map (M *ᵥ ·)) U) (fill opt V) := by
  rw [read_pull g] at h ⊢
  intro e
  by_cases a : e ∈ Set.range middle
  · obtain ⟨f,rfl⟩ := a
    rw [fill_in, move_middle, fill_in, h f]
    rfl
  · have b := mt (rotated_range g e).mp a
    rw [fill_out a, fill_out b]
    simp only [rotated_light]
    split_ifs <;> simp [minus_fixed]

theorem middle_pull (g : Frame M) {U V : Links} (h : PulledBack M U V) :
    PulledBack M (readMiddle U) (readMiddle V) := by
  rw [read_pull g] at h ⊢
  intro e
  have a := h (middle e)
  rw [move_middle] at a
  exact a

end
end TargetBareDifferences

#print axioms TargetBareDifferences.rotated_range
#print axioms TargetBareDifferences.rotated_light
#print axioms TargetBareDifferences.fill_pull
#print axioms TargetBareDifferences.middle_pull
