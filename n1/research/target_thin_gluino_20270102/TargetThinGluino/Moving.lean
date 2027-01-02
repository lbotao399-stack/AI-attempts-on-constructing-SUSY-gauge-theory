import TargetThinGluino.Absent

/-! Finite lists of gauge-dependent rows, all evaluated on the same links. No gauge invariance, independence or smoothness is required. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

abbrev Stencil (k : ℕ+) := List (Links k → Component k → ℂ)

def atField (w : Stencil N) (U : Links N) : Rows (Component N) := w.map (fun f => f U)

theorem tame_sub {V : Type} [AddCommGroup V] [Module ℂ V] {a b : Links N → V}
    (ha : Tame a) (hb : Tame b) : Tame (fun U => a U - b U) := by
  simp only [sub_eq_add_neg]
  exact ha.add (hb.map (-LinearMap.id))

theorem tame_letter {u : Links N → Component N → ℂ} (h : Tame u) :
    Tame (fun U => letter (u U)) := by
  refine Tame.sum Finset.univ (f := fun j U => u U j • X j) ?_
  intro j
  have a := h (LinearMap.proj j)
  exact Tame.smul a.1 a.2 (tame_const (X j))

theorem tame_stencil (w : Stencil N) (h : ∀ u ∈ w, Tame u) :
    Tame (fun U => product (atField w U)) ∧
    ∀ r : Component N, Tame (fun U => erase r (atField w U)) := by
  induction w with
  | nil =>
    exact ⟨tame_const _, fun _ => tame_const _⟩
  | cons u w ih =>
    obtain ⟨p,q⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hu := h u (List.mem_cons_self)
    have hl := tame_letter hu
    constructor
    · change Tame (fun U => letter (u U) * product (atField w U))
      exact Tame.mul hl p
    · intro r
      change Tame (fun U => u U r • product (atField w U) - letter (u U) * erase r (atField w U))
      have a := hu (LinearMap.proj r)
      exact tame_sub (Tame.smul a.1 a.2 p) (Tame.mul hl (q r))

end
end TargetThinGluino

#print axioms TargetThinGluino.Stencil
#print axioms TargetThinGluino.atField
#print axioms TargetThinGluino.tame_sub
#print axioms TargetThinGluino.tame_letter
#print axioms TargetThinGluino.tame_stencil
