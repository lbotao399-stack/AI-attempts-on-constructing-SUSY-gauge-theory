import GoT.Lib.Deriv

/-!
# Conjugation of tests preserves compact support
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

theorem cj_support {f : Test} (h : HasCompactSupport f) :
    HasCompactSupport (Deriv.cj f) := by
  change HasCompactSupport (fun x => conj (f x))
  exact h.comp_left (g := conj) (map_zero _)

#print axioms WeakWard.cj_support
end WeakWard
