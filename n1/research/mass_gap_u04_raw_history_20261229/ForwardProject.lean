import XuGap.ForwardChannel
import XuGap.ForwardTilt

/-!
# Passing a prefix density through a retained record

The new draw must factor through the record that survives. Both the
tag likelihoods and the link predictions will be checked separately.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace XuGap.Forward

variable {S X V : Type} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace V]

theorem map_density (μ : Measure S) {p : S → X} {a : X → ℝ≥0∞}
    (hp : Measurable p) (ha : Measurable a) :
    (μ.withDensity (a ∘ p)).map p = (μ.map p).withDensity a := by
  ext E he
  rw [Measure.map_apply hp he,withDensity_apply _ (hp he),withDensity_apply _ he,
    Measure.restrict_map hp he,lintegral_map ha hp]
  rfl

theorem project_step (μ : Measure S) [IsFiniteMeasure μ] (ν : Measure V) [SFinite ν]
    {p : S → X} (hp : Measurable p)
    {b : S × V → ℝ≥0∞} {d : X × V → ℝ≥0∞} (hd : Measurable d)
    (he : ∀ s v, b (s,v) = d (p s,v)) :
    (densityStep ν b μ).map (Prod.map p id) = densityStep ν d (μ.map p) := by
  have hx : Measurable (Prod.map p (id : V → V)) :=
    (hp.comp measurable_fst).prodMk measurable_snd
  have h : b = d ∘ Prod.map p id := funext fun z => he z.1 z.2
  have hprod := Measure.map_prod_map μ ν hp (measurable_id (α := V))
  rw [Measure.map_id] at hprod
  rw [densityStep,h,map_density _ hx hd,← hprod,densityStep]

theorem project_weight (μ : Measure S) (ν : Measure V) [SFinite ν]
    {p : S → X} (hp : Measurable p) {a : S → ℝ≥0∞} (ha : Measurable a)
    [IsFiniteMeasure (μ.withDensity a)]
    {b : S × V → ℝ≥0∞} {d : X × V → ℝ≥0∞} (hb : Measurable b) (hd : Measurable d)
    (he : ∀ s v, b (s,v) = d (p s,v)) :
    ((densityStep ν b μ).withDensity (fun z => a z.1)).map (Prod.map p id) =
      densityStep ν d ((μ.withDensity a).map p) := by
  rw [densityStep,past_density _ _ ha hb]
  exact project_step _ _ hp hd he

theorem project_draw (μ : Measure S) (ν : Measure V) [SFinite ν]
    {p : S → X} (hp : Measurable p) {a : S → ℝ≥0∞} (ha : Measurable a)
    [IsFiniteMeasure (μ.withDensity a)] :
    ((μ.prod ν).withDensity (fun z => a z.1)).map (Prod.map p id) =
      ((μ.withDensity a).map p).prod ν := by
  rw [← prod_withDensity_left ha,← Measure.map_prod_map _ _ hp measurable_id,Measure.map_id]

#print axioms XuGap.Forward.map_density
#print axioms XuGap.Forward.project_step
#print axioms XuGap.Forward.project_weight
#print axioms XuGap.Forward.project_draw

end XuGap.Forward
