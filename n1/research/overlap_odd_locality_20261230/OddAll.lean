import OddDense
import OddSpan

/-!
# Compact spacelike anticommutation on the entire common smooth domain
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open CurrentBalance VacuumBalance

theorem compact_all (s : Seed T) (d : Data T) (ht : Invariant T) (hu : UniqueLine T)
    (c : Cyclic T) (V W : T.L) (pV : T.par V = -V) (pW : T.par W = -W) (f g : Test)
    (cf : HasCompactSupport f) (cg : HasCompactSupport g) (h : Spacelike f g) :
    pair T V W f g = 0 :=
  extend_zero c _ _ (adj_pair d V W f g) (compact_span s d ht hu V W pV pW f g cf cg h)

#print axioms OddLocal.compact_all
end OddLocal
