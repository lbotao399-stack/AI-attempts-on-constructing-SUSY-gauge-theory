import WkMargin
import WkTarget

/-!
# A growing family eventually covers each compact insertion
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

open LocalStress

theorem eventually_diamond (h : Test) (c : HasCompactSupport h) {R : ℕ → ℝ}
    (a : Tendsto R atTop atTop) : ∀ᶠ n in atTop, InDiamond (R n) h := by
  have k : Continuous (fun x : E4 => |x 0| + √(spaceSq x)) :=
    (show Continuous (fun x : E4 => |x 0|) by fun_prop).add space_continuous.sqrt
  obtain ⟨b,hb⟩ := (c.isCompact.image k).bddAbove
  filter_upwards [a.eventually (eventually_gt_atTop b)] with n hn x hx
  exact lt_of_le_of_lt (hb (Set.mem_image_of_mem _ hx)) hn

theorem subtract_action {A Q B F Z : Module.End ℂ T.U.smooth}
    (e : A * F - B * A = Z) (d : Q * F - B * Q = Z) :
    (A-Q) * F = B * (A-Q) := by
  rw [sub_mul,mul_sub]
  apply sub_eq_zero.mp
  calc
    _ = (A * F - B * A) - (Q * F - B * Q) := by abel
    _ = 0 := by rw [e,d,sub_self]

#print axioms WeakWard.eventually_diamond
#print axioms WeakWard.subtract_action
end WeakWard
