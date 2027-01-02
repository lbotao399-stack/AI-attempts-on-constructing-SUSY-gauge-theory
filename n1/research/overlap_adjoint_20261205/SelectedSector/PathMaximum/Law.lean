import TreeTail.Witness

/-! The output space retains all intermediate states. The capped payoff pays the threshold on a hit and the terminal exponential otherwise. -/
namespace XuGap.PathMaximum
noncomputable section
open scoped BigOperators

open MeasureTheory Filter
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
variable {μ : Measure Y} {ν : Measure Z}
    {p a h : X → Y → ℝ} {q b k : Y → Z → ℝ}

def cap (t u v : ℝ) := if t ≤ v then t else u

theorem cap_le {u v : ℝ} (h : u ≤ v) (t : ℝ) : cap t u v ≤ t := by
  unfold cap
  split
  · exact le_rfl
  · next h' => exact h.trans (le_of_not_ge h')

theorem cap_split (t u v r s : ℝ) :
    cap t (u+r) (max v (u+s)) = if t ≤ v then t else u + cap (t-u) r s := by
  by_cases e : t ≤ v
  · rw [if_pos e,cap,if_pos (e.trans (le_max_left _ _))]
  · by_cases f : t-u ≤ s
    · rw [if_neg e,cap,cap,if_pos f,if_pos ((sub_le_iff_le_add'.mp f).trans (le_max_right _ _))]
      ring
    · have g : ¬ t ≤ max v (u+s) := fun d => f (sub_le_iff_le_add'.mpr ((le_max_iff.mp d).resolve_left e))
      rw [if_neg e,cap,cap,if_neg f,if_neg g]

structure Data (p a h : X → Y → ℝ) : Prop where
  density : Measurable (Function.uncurry p)
  last : Measurable (Function.uncurry a)
  high : Measurable (Function.uncurry h)
  order : ∀ x y, a x y ≤ h x y
  positive : ∀ x y, 0 ≤ p x y
  bound : ∃ C : ℝ, ∀ x y, p x y ≤ C

structure Law (μ : Measure Y) (p a h : X → Y → ℝ) : Prop extends Data p a h where
  mass : ∀ x, (∫ y, p x y ∂μ) = 1
  stopped : ∀ x t, (∫ y, p x y * Real.exp (cap t (a x y) (h x y)) ∂μ) ≤ 1

end
end XuGap.PathMaximum
#print axioms XuGap.PathMaximum.cap
#print axioms XuGap.PathMaximum.cap_le
#print axioms XuGap.PathMaximum.cap_split
#print axioms XuGap.PathMaximum.Data
#print axioms XuGap.PathMaximum.Law
