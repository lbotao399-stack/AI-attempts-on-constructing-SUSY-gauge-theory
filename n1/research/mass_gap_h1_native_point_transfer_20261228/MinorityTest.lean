import D4Bridge.MinorityCost

/-! A lower bound against all measurable configuration selectors is equivalent to a lower bound on the common mass. The selector may depend on the entire configuration. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {F G C : Y → ℝ}

theorem shared_test_iff (f : Integrable F μ) (g : Integrable G μ) (k : ℝ) :
    k ≤ sharedIntegral μ F G ↔
    ∀ s : Set Y, MeasurableSet s → k ≤ ∫ y, s.piecewise F G y ∂μ := by
  constructor
  · intro b s hs
    have ip : Integrable (s.piecewise F G) μ := by
      have h : s.piecewise F G = s.indicator F + sᶜ.indicator G := by
        funext y
        by_cases a : y ∈ s <;> simp [Set.piecewise, a]
      rw [h]
      exact (f.indicator hs).add (g.indicator hs.compl)
    refine b.trans (integral_mono (show Integrable (fun y => min (F y) (G y)) μ from f.inf g)
      ip fun y => ?_)
    by_cases a : y ∈ s
    · rw [Set.piecewise_eq_of_mem _ _ _ a]
      exact min_le_left _ _
    rw [Set.piecewise, if_neg a]
    exact min_le_right _ _
  intro b
  let u := f.1.mk F
  let v := g.1.mk G
  let s := {y | u y ≤ v y}
  have hs : MeasurableSet s :=
    measurableSet_le f.1.stronglyMeasurable_mk.measurable g.1.stronglyMeasurable_mk.measurable
  apply (b s hs).trans_eq
  apply integral_congr_ae
  filter_upwards [f.1.ae_eq_mk, g.1.ae_eq_mk] with y fy gy
  change F y = u y at fy
  change G y = v y at gy
  by_cases h : y ∈ s
  · have r : F y ≤ G y := fy.trans_le ((show u y ≤ v y from h).trans_eq gy.symm)
    exact (Set.piecewise_eq_of_mem _ _ _ h).trans (min_eq_left r).symm
  have r : G y ≤ F y :=
    gy.trans_le ((le_of_not_ge (show ¬ u y ≤ v y from h)).trans_eq fy.symm)
  rw [Set.piecewise, if_neg h, min_eq_right r]

#print axioms XuGap.NativeSchwartz.shared_test_iff
end XuGap.NativeSchwartz
