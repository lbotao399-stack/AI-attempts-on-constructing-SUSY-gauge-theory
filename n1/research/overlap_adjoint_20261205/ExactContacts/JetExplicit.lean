import ExactContacts.JetDecode

/-!
# An explicit faithful example with both exact laws

Faithfulness here means recovery from the coefficient tables.
It is independent of the possible null fields of the limit.
-/

noncomputable section
open Filter GoT LatticeGap LatticeDag LatticeDag.OneMap TotalJets
open LatticeCharacter OrderedIndex
namespace ExactContacts.Seed
open Jet

variable {tr : Trajectory} (p : Box tr)

def exampleSeed := (bare p).derived

theorem example_source :
    (exampleSeed p).source0 = (exampleSeed p).zero := half_fixed (bare p).derived_aligned

theorem example_zero : (exampleSeed p).zero =
    Jet.family (fun _ => canonical tr) (fun _ => canonical_covariant tr) := by
  change Jet.family (fun _ => halfTurnMean (canonical tr)) _ = _
  simp only [half_fixed (canonical_aligned tr)]

theorem example_same : (exampleSeed p).source = (exampleSeed p).zero := by
  rw [source]
  split
  · apply example_source
  rw [example_zero]
  rfl

theorem example_coincide : (exampleSeed p).ordered = (exampleSeed p).ordered0 := by
  rw [ordered,ordered0,example_source,example_same]

theorem example_access :
    ∃ b, Represents b ∧ ∀ k, ∀ᶠ N in atTop, ∀ i, ∀ V ∈ Label.dim k,
      readRows b ((exampleSeed p).ordered.ren i N V) = V ∧
      readRows b (undoRows (tr.a N) ((ordinary (exampleSeed p).ordered).ren i N V)) = V := by
  obtain ⟨b,a⟩ := TotalJets.retraction
  refine ⟨b,a,fun k => ?_⟩
  have r : Jet.Lift (exampleSeed p).zero := by
    rw [example_zero]
    exact lift_extension _ _ (fun _ => canonical_lift tr)
  have t : Regular (exampleSeed p).zero := by
    rw [example_zero]
    exact family_reg _ _
  simp only [ordered,example_same]
  exact r.uniform t (exampleSeed p).zero_symm a p k

end ExactContacts.Seed
