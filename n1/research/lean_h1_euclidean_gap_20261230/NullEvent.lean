import NullFubini

/-!
# A positive parameter avoiding an event

Reduce the event to a scalar indicator, so that no measurability
of the selected lift is needed.
-/
noncomputable section
open MeasureTheory Set
namespace XuGap

theorem select_positive_event {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ℕ → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (F : X → ℝ → Y) (hf : Measurable (Function.uncurry F)) {s : Set Y}
    (hs : MeasurableSet s)
    (null : ∀ x, volume {u : ℝ | 0 < u ∧ F x u ∈ s} = 0) :
    ∃ u : ℝ, 0 < u ∧ ∀ i, μ i {x | F x u ∈ s} = 0 := by
  let f (x : X) (u : ℝ) := s.indicator (fun _ => (1:ℝ)) (F x u)
  have h : Measurable (Function.uncurry f) := (measurable_const.indicator hs).comp hf
  have test (x u) : f x u ∈ ({1} : Set ℝ) ↔ F x u ∈ s := by
    by_cases e : F x u ∈ s <;> simp [f,e]
  have d := select_positive_parameter μ f h (measurableSet_singleton (1:ℝ)) (by
    intro x
    simpa only [test] using null x)
  simpa only [test] using d

#print axioms XuGap.select_positive_event
end XuGap
