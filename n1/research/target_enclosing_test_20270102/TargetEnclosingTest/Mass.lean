import TargetEnclosingTest.Pieces

/-! Bound the sum of the component by its fourth-power enclosing volume. An estimate on isolated compact tests suffices, with no factor for the number of frames. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
open MeasureTheory
def IsolatedBound (x : J → E4) (w L : ℝ) (Z : Tst →+ ℂ) : Prop :=
  ∀ (i : Fin (menu J)) (f : Tst), HasCompactSupport f →
    (∀ y ∈ tsupport f, Isolated x i w y) → ‖Z f‖ ≤ L * ∫ y, ‖f y‖

theorem uniform_reading {x : J → E4} {w L : ℝ} {Z : Tst →+ ℂ}
    (h : IsolatedBound x w L Z) (p : 0 < w) {f : Tst} (t : HasCompactSupport f)
    (b : ∀ y ∈ tsupport f, ∑ i, patch x p i y = 1) :
    ‖Z f‖ ≤ L * ∫ y, ‖f y‖ := by
  conv_lhs => rw [← piece_add p t b,map_sum]
  rw [← piece_total p t b,Finset.mul_sum]
  refine (norm_sum_le ..).trans <| Finset.sum_le_sum fun i _ => ?_
  have a := piece_support (x := x) p t i
  exact h i _ (HasCompactSupport.of_support_subset_isCompact t
    (fun _ e => (a (subset_closure e)).1)) (fun _ e => margin p (a e).2)

theorem footprint {f : Tst} {D r b : ℝ} (d : 0 ≤ D) (p : 0 < r)
    (t : tsupport f ⊆ region D r) (l : ∀ y, ‖f y‖ ≤ b) :
    ∫ y, ‖f y‖ ≤ measureFactor D * r^4 * b := by
  have m : MeasurableSet (region D r) := measurableSet_closedBall
  have a : IntegrableOn (fun _ => b) (region D r) volume :=
    integrableOn_const measure_closedBall_lt_top.ne
  rw [← volume_region d p, ← smul_eq_mul, ← integral_indicator_const b m]
  apply integral_mono f.integrable.norm (a.integrable_indicator m)
  intro y
  by_cases h : y ∈ region D r
  · rw [Set.indicator_of_mem h]
    exact l y
  · have e : f y = 0 := by
      by_contra q
      exact h (t (subset_closure (show y ∈ Function.support f from q)))
    simp [h,e]

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.IsolatedBound
#print axioms TargetEnclosingTest.uniform_reading
#print axioms TargetEnclosingTest.footprint
