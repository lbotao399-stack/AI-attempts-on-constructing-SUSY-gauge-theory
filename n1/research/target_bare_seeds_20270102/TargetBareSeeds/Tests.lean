import TargetBareSeeds.Difference
import TargetBareDifferences.Frame

/-! A list of signed lattice directions acts on the test in the outside-to-inside order. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
open TargetBareDifferences (Axis Path)

def step (a : Axis) (f : Test) := if a.2 then -lower a.1 f else lower a.1 f

def applyTests : Path → Test → Test
  | [],f => f
  | a :: w,f => applyTests w (step a f)

theorem step_sub (a : Axis) (f : Test) : tsupport (step a f) ⊆ tsupport f := by
  unfold step
  split
  · exact (tsupport_neg _).subset.trans (lower_sub _ _)
  · exact lower_sub _ _

theorem support (w : Path) (f : Test) : tsupport (applyTests w f) ⊆ tsupport f := by
  induction w generalizing f with
  | nil => exact Set.Subset.rfl
  | cons a w ih => exact (ih _).trans (step_sub _ _)

abbrev Term (V : Type) := V × Path

def action {V : Type} (f : Test) (t : Term V) : V × Test := (t.1,applyTests t.2 f)

def actions {V : Type} (s : List (Term V)) (f : Test) : Word V := s.map (action f)

theorem seed_support {V : Type} {s : List (Term V)} {f : Test} {e : V × Test}
    (h : e ∈ actions s f) : tsupport e.2 ⊆ tsupport f := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
  exact support z.2 f

theorem at_seed {V : Type} (v : V) (f : Test) : actions [(v,[])] f = [(v,f)] := rfl

end
end TargetBareSeeds

#print axioms TargetBareSeeds.step
#print axioms TargetBareSeeds.applyTests
#print axioms TargetBareSeeds.step_sub
#print axioms TargetBareSeeds.support
#print axioms TargetBareSeeds.Term
#print axioms TargetBareSeeds.action
#print axioms TargetBareSeeds.actions
#print axioms TargetBareSeeds.seed_support
#print axioms TargetBareSeeds.at_seed
