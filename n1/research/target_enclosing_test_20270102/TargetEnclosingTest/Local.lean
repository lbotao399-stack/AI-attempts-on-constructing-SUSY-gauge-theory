import TargetEnclosingTest.Peel

/-! An isolated point may use a neighborhood of its own. Combine the local estimates with no dependence on the number, positions or size of the neighborhoods. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
open MeasureTheory
def Within (Z : Tst →+ ℂ) (L : ℝ) (u : E4) (s : ℝ) : Prop :=
  ∀ f : Tst, tsupport f ⊆ Metric.closedBall u s → ‖Z f‖ ≤ L * ∫ y, ‖f y‖

theorem combine {V : Type*} (x : V → E4) (s : V → ℝ) (p : ∀ u, 0 < s u)
    {Z : Tst →+ ℂ} {L : ℝ} (b : ∀ u, Within Z L (x u) (s u)) (t : Finset V)
    (f : Tst) (q : HasCompactSupport f)
    (h : tsupport f ⊆ ⋃ u ∈ t, Metric.ball (x u) (s u / 2)) :
    ‖Z f‖ ≤ L * ∫ y, ‖f y‖ := by
  classical
  induction t using Finset.induction_on generalizing f with
  | empty =>
    have e : f = 0 := by
      ext y
      change f y = 0
      by_contra a
      have m := h (subset_closure (show y ∈ Function.support f from a))
      simp at m
    simp [e]
  | @insert u t _ ih =>
    let g := part (x u) (p u) q
    have d : tsupport (f-g) ⊆ tsupport f \ Metric.ball (x u) (s u/2) :=
      remove_support _ _ _
    have k : HasCompactSupport (f-g) :=
      IsCompact.of_isClosed_subset q (isClosed_tsupport _) (d.trans Set.sdiff_subset)
    have v : tsupport (f-g) ⊆ ⋃ u ∈ t, Metric.ball (x u) (s u / 2) := by
      intro y l
      have a := h (d l).1
      simp only [Set.mem_iUnion,exists_prop,Finset.mem_insert] at a ⊢
      obtain ⟨j,m,n⟩ := a
      rcases m with rfl|m
      · exact ((d l).2 n).elim
      · exact ⟨j,m,n⟩
    calc
      _ = ‖Z g + Z (f-g)‖ := by rw [map_sub,add_sub_cancel]
      _ ≤ ‖Z g‖ + ‖Z (f-g)‖ := norm_add_le _ _
      _ ≤ L * (∫ y, ‖g y‖) + L * (∫ y, ‖(f-g) y‖) :=
        add_le_add (b u g (part_support _ _ _)) (ih _ k v)
      _ = _ := by rw [← mul_add]; exact congrArg (L * ·) (part_mass _ _ _)

def AtPoints (x : J → E4) (w L : ℝ) (Z : Tst →+ ℂ) : Prop :=
  ∀ (i : Fin (menu J)) (u : E4), Isolated x i w u → ∃ s : ℝ, 0 < s ∧ Within Z L u s

theorem local_to_isolated {x : J → E4} {w L : ℝ} {Z : Tst →+ ℂ}
    (b : AtPoints x w L Z) : IsolatedBound x w L Z := by
  intro i f q c
  choose r p a using fun u : tsupport f => b i u (c u u.property)
  let U := fun u : tsupport f => Metric.ball u.val (r u / 2)
  obtain ⟨t,h⟩ := IsCompact.elim_finite_subcover q U (fun _ => Metric.isOpen_ball)
    (fun y l => Set.mem_iUnion.mpr ⟨⟨y,l⟩,Metric.mem_ball_self (half_pos (p ⟨y,l⟩))⟩)
  exact combine Subtype.val r p a t f q h

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.Within
#print axioms TargetEnclosingTest.combine
#print axioms TargetEnclosingTest.AtPoints
#print axioms TargetEnclosingTest.local_to_isolated
