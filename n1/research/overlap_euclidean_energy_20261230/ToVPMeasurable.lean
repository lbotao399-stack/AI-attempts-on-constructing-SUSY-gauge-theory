import ToVPInput

/-! Measurability follows from continuous profiles. There is no topology on the
alphabet or measurability assumption on a chosen family of representatives. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace OSInsertion
variable {X W : Type} [MeasureSpace X] [MetricSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [SFinite (volume : Measure X)]
  {C : Set X} {g : X → ℂ} {p : X → ℕ → X → ℝ} {F : W → X → ℂ} {Z : X × X → ℂ}
  {K : W → W → ℂ} {b : W} {u : X → ℕ → W}

theorem entry_measurable (r : Profiles K b g u C p F Z) (a : W) (j : ℕ) :
    AEStronglyMeasurable (fun x => g x * K a (u x j)) volume := by
  classical
  let f := C.piecewise (F a) (fun _ => 0)
  have mf : Measurable f :=
    (r.entry a).measurable_piecewise continuousOn_const r.compact.measurableSet
  have m : StronglyMeasurable (Function.uncurry (fun x y => p x j y • f y)) :=
    ((r.joint j).measurable.smul (mf.comp measurable_snd)).stronglyMeasurable
  have eq : (fun x => g x * K a (u x j)) = fun x => g x * average (p x j) f := by
    funext x
    by_cases h : g x = 0
    · simp [h]
    rw [r.one a x h j]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    by_cases e : p x j y = 0
    · simp [e]
    have sy := ((r.localize x h).bump j).supp e
    simp [f,Set.piecewise,sy]
  rw [eq]
  exact (r.weight.stronglyMeasurable.mul m.integral_prod_right).aestronglyMeasurable

#print axioms OSInsertion.entry_measurable
end OSInsertion
