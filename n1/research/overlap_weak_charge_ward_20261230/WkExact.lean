import WkMatrix
import WkDual
import WkInsert
import WkAction

/-!
# Upgrading a stabilized local action from matrix entries to the smooth domain
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

theorem exact_action (c : VacuumBalance.Core T) (d : OddLocal.Cyclic T)
    {J V Y : T.L} {h g : Test} (ch : HasCompactSupport h)
    {X : ℕ → Module.End ℂ T.U.smooth} {Q : Module.End ℂ T.U.smooth}
    (q : MatrixLimit T X Q) (e : ∀ᶠ n in atTop, act T V h (X n) = act T V h (T.field J g))
    (r : Q * T.field V h - T.field (T.par V) h * Q = T.field Y h) :
    act T V h (T.field J g) = T.field Y h := by
  have j := reflected c (T.par V) h
  have k := reflected c J g
  have a := reflected c V h
  refine extend d ⟨_,(k.mul a).sub (j.mul k)⟩ ⟨_, reflected c Y h⟩ ?_
  intro v hv w hw
  have m := transfer q (fun _ z => insert V h ch z)
    (fun _ z => insert _ _ (cj_support ch) z) j (C := act T V h (T.field J g)) e v hv w hw
  rwa [r] at m

#print axioms WeakWard.exact_action
end WeakWard
