import Std

/-! An implementation-independent topological path core. An open predicate is defined using
neighborhoods, and connectedness is the clopen separation property. The spectral inputs below
are lower semicontinuity of both counts and exhaustion of dimension at every regular point. -/
universe u
namespace D10Core

def OpenBy {X : Type u} (nbhd : X → (X → Prop) → Prop) (p : X → Prop) : Prop :=
  ∀ t, p t → ∃ u, nbhd t u ∧ ∀ s, u s → p s

def PreconnectedBy {X : Type u} (nbhd : X → (X → Prop) → Prop) : Prop :=
  ∀ p : X → Prop, OpenBy nbhd p → OpenBy nbhd (fun t => ¬p t) → ∀ t s, p t → p s

theorem zero_of_inertia_mismatch {X : Type u} (nbhd : X → (X → Prop) → Prop)
    (meet : ∀ t u v, nbhd t u → nbhd t v → nbhd t (fun s => u s ∧ v s))
    (conn : PreconnectedBy nbhd) (neg pos : X → Nat) (d : Nat) (singular : X → Prop)
    (sums : ∀ t, neg t + pos t ≤ d) (regular : ∀ t, ¬ singular t → neg t + pos t = d)
    (lowerNeg : ∀ t, ∃ u, nbhd t u ∧ ∀ s, u s → neg t ≤ neg s)
    (lowerPos : ∀ t, ∃ u, nbhd t u ∧ ∀ s, u s → pos t ≤ pos s)
    (a b : X) (mismatch : neg a ≠ neg b) : ∃ t, singular t := by
  classical
  apply Classical.byContradiction
  intro hnone
  have hregular t := regular t (fun h => hnone ⟨t, h⟩)
  have stable (t : X) : ∃ u, nbhd t u ∧ ∀ s, u s → neg s = neg t := by
    obtain ⟨u, hu, hneg⟩ := lowerNeg t
    obtain ⟨v, hv, hpos⟩ := lowerPos t
    refine ⟨_, meet t u v hu hv, ?_⟩
    intro s hs
    have := sums s
    have := hregular t
    have := hneg s hs.1
    have := hpos s hs.2
    omega
  let p := fun t => neg t = neg a
  have hopen : OpenBy nbhd p := by
    intro t ht
    obtain ⟨u, hu, h⟩ := stable t
    exact ⟨u, hu, fun s hs => (h s hs).trans ht⟩
  have hcompl : OpenBy nbhd (fun t => ¬p t) := by
    intro t ht
    obtain ⟨u, hu, h⟩ := stable t
    exact ⟨u, hu, fun s hs hsa => ht ((h s hs).symm.trans hsa)⟩
  exact mismatch (conn p hopen hcompl a b rfl).symm
end D10Core
#print axioms D10Core.zero_of_inertia_mismatch
