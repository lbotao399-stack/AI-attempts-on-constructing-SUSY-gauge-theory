import LatticeCharacter.Bounded
import LatticeDag.FieldNodes

/-! The state of an arbitrary word is a polynomial curve under a polynomial motion of its labels. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open GoT GoT.Theory GoT.WardLib LatticeGap LatticeDag.FieldNodes
namespace LatticeCharacter

variable {T : Theory}

def replace (c : Module.End ℂ T.L) (w : List (T.L × Test)) : List (T.L × Test) :=
  w.map fun p => (c p.1,p.2)

def compact (w : List (T.L × Test)) : Prop := ∀ p ∈ w, HasCompactSupport p.2

def state (T : Theory) (w : List (T.L × Test)) : T.U.smooth := wop T w T.Ω

theorem state_cons (V : T.L) (f : Test) (w : List (T.L × Test)) :
    state T ((V,f) :: w) = T.field V f (state T w) := by
  rw [state,wop_cons,Module.End.mul_apply]; rfl

theorem replace_compact (c : Module.End ℂ T.L) {w : List (T.L × Test)} (h : compact w) :
    compact (replace c w) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact h q hq

theorem state_curve {a : ℂ → Module.End ℂ T.L} (h : ∀ V, Curve fun z => a z V)
    (w : List (T.L × Test)) : Curve fun z => state T (replace (a z) w) := by
  induction w with
  | nil => exact Curve.fixed (state T [])
  | cons p w ih =>
    have step := (h p.1).linear (T.field.flip p.2)
    exact step.action ih

theorem state_rigid {a : ℂ → Module.End ℂ T.L} (h : ∀ V, Curve fun z => a z V)
    {w : List (T.L × Test)} (b : ∀ n : ℕ,
      ‖(state T (replace (a n) w) : T.H)‖ = ‖(state T w : T.H)‖) (z : ℂ) :
    state T (replace (a z) w) = state T (replace (a 0) w) :=
  Subtype.ext (((state_curve h w).linear T.U.smooth.subtype).rigid
    (M := ‖(state T w : T.H)‖) (fun n => (b n).le) z)

end LatticeCharacter

#print axioms LatticeCharacter.state_cons
#print axioms LatticeCharacter.replace_compact
#print axioms LatticeCharacter.state_curve
#print axioms LatticeCharacter.state_rigid
