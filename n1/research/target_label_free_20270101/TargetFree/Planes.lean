import Mathlib

/-! The independent unordered spin pairs and oriented two-planes in dimension four. -/

namespace TargetFree
open Matrix
noncomputable section

abbrev Axis := Fin 4
abbrev Plane := {i : Axis × Axis // i.1 < i.2}
abbrev Odd := Plane × Axis
abbrev Labels := Plane ⊕ Odd

theorem counts :
    Fintype.card Plane = 6 ∧ Fintype.card Odd = 24 ∧ Fintype.card Labels = 30 := by
  have h : Fintype.card Plane = 6 := by decide
  simp [Labels, Odd, h, Axis]

theorem pair_sum (f : Axis → Axis → ℂ) (h : ∀ x, f x x = 0) :
    (∑ x, ∑ y, f x y) = ∑ p : Plane, (f p.val.1 p.val.2 + f p.val.2 p.val.1) := by
  let g (x y : Axis) := if x < y then f y x else 0
  have hg : ∑ x, ∑ y, g x y = ∑ y, ∑ x, g x y := Finset.sum_comm
  have hv : ∀ x y, f x y = (if x < y then f x y else 0) + g y x := by
    intro x y
    rcases lt_trichotomy x y with a|a|a
    · simp [g,a,a.not_gt]
    · subst y; simp [g,h]
    · simp [g,a,a.not_gt]
  have hs := Finset.sum_subtype (p := fun p : Axis × Axis => p.1 < p.2) (F := inferInstanceAs (Fintype Plane))
    (Finset.univ.filter fun p => p.1 < p.2) (by simp)
    (fun p => f p.1 p.2 + f p.2 p.1)
  change _ = ∑ p : {p : Axis × Axis // p.1 < p.2}, (f p.val.1 p.val.2 + f p.val.2 p.val.1)
  rw [← hs, Finset.sum_filter, Fintype.sum_prod_type]
  calc
    _ = ∑ x, ∑ y, ((if x < y then f x y else 0) + g y x) := by
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hv x y
    _ = ∑ x, ∑ y, ((if x < y then f x y else 0) + g x y) := by
      simp only [Finset.sum_add_distrib]
      rw [hg]
    _ = _ := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [g]
      split <;> simp

/-- Second compound with each oriented plane used exactly once. -/
def compound (S : Matrix Axis Axis ℂ) : Matrix Plane Plane ℂ :=
  Matrix.of fun i j =>
    S i.val.1 j.val.1 * S i.val.2 j.val.2 - S i.val.1 j.val.2 * S i.val.2 j.val.1

end
end TargetFree

#print axioms TargetFree.counts
#print axioms TargetFree.pair_sum
#print axioms TargetFree.compound
