import SectorAssembly
import Mathlib.MeasureTheory.Measure.WithDensity

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace DotD12CentralLaw

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The density of the original central state, not a fresh sector measure. -/
noncomputable def density (μ : Measure X) (F : X → Y) (N : Set Y) : X → ℝ≥0∞ :=
  (F ⁻¹' N).indicator fun _ => ((μ.map F) N)⁻¹

/-- The weighted original central law restricts the original probability. -/
theorem central_law (μ : Measure X) (F : X → Y) {N : Set Y}
    (hF : Measurable F) (hN : MeasurableSet N) :
    μ.withDensity (density μ F N) =
    ((μ.map F) N)⁻¹ • μ.restrict (F ⁻¹' N) := by
  unfold density
  rw [withDensity_indicator (hF hN), withDensity_const]

variable [PseudoMetricSpace Y]

/-- Pushing the weighted original law through the actual coordinate map
is exactly the normalized neighborhood law used in the selected sector. -/
theorem pushforward_central_law (μ : Measure X) (F : X → Y) {N : Set Y}
    (hF : Measurable F) (hN : MeasurableSet N) :
    (μ.withDensity (density μ F N)).map F =
      DotD12Average.localLaw (μ.map F) N := by
  rw [central_law μ F hF hN, Measure.map_smul, DotD12Average.localLaw,
    Measure.restrict_map hF hN]

/-- If the original central law is the law of a vector state, its word
expectations use precisely the same normalized restriction, by change
of variables. This is the measure-theoretic part of the vector bridge. -/
theorem original_word_expectation (μ : Measure X) (F : X → Y) {N : Set Y}
    (hF : Measurable F) (hN : MeasurableSet N) {w : Y → ℂ}
    (hw : Measurable w) :
    (∫ x, w (F x) ∂μ.withDensity (density μ F N)) =
    ∫ y, w y ∂DotD12Average.localLaw (μ.map F) N := by
  rw [← pushforward_central_law μ F hF hN]
  exact (integral_map hF.aemeasurable hw.aestronglyMeasurable).symm

end DotD12CentralLaw
#print axioms DotD12CentralLaw.central_law
#print axioms DotD12CentralLaw.pushforward_central_law
#print axioms DotD12CentralLaw.original_word_expectation

namespace DotD12CentralLaw

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]

/-- Same original central law, same selected point, one sequence for
every fixed measurable word. Its total mass is one, and expectations
converge to the selected word value. The realization as a central
Hilbert-space vector is a separate physical representation input. -/
theorem selected_original_laws (μ : Measure X) [IsProbabilityMeasure μ]
    (F : X → Y) (G : Set X) (words : ℕ → Y → ℂ) (coords : ℕ → Y → ℝ)
    (s : DotD12Assembly.Selected μ F G words coords)
    (hF : Measurable F) (hw : ∀ j, Measurable (words j)) :
    let N := fun n => Metric.ball s.point (DotD12Assembly.radius n) ∩ s.Kcore
    let laws := fun n => μ.withDensity (density μ F (N n))
    (∀ n, IsProbabilityMeasure (laws n)) ∧
    ∀ j, Tendsto (fun n => ∫ x, words j (F x) ∂laws n) atTop (𝓝 (words j s.point)) := by
  dsimp only
  let N := fun n => Metric.ball s.point (DotD12Assembly.radius n) ∩ s.Kcore
  have hN : ∀ n, MeasurableSet (N n) := fun _ =>
    Metric.isOpen_ball.measurableSet.inter s.core_compact.isClosed.measurableSet
  letI : IsProbabilityMeasure (μ.map F) := μ.isProbabilityMeasure_map hF.aemeasurable
  constructor
  · intro n
    constructor
    have hp := DotD12Average.localLaw_prob (μ.map F) (s.neighborhood_pos n)
    have hmap := pushforward_central_law μ F hF (hN n)
    calc
      μ.withDensity (density μ F (N n)) Set.univ =
          ((μ.withDensity (density μ F (N n))).map F) Set.univ := by
            rw [Measure.map_apply hF MeasurableSet.univ, preimage_univ]
      _ = DotD12Average.localLaw (μ.map F) (N n) Set.univ := by rw [hmap]
      _ = 1 := hp.measure_univ
  · intro j
    have h := s.word_limit j
    convert h using 1
    funext n
    exact original_word_expectation μ F hF (hN n) (hw := hw j)

end DotD12CentralLaw
#print axioms DotD12CentralLaw.selected_original_laws
