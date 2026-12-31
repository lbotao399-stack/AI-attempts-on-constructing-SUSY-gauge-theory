import TargetProductReadings.FineLaw
import TargetProductReadings.TameFields

/-! Finite expansion under one gauge integral. Integrability is proved before interchanging the sum. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {N : ℕ+} {c : SU2 → ℝ} {k : ℕ}

theorem sum_expectation {ι : Type} [Fintype ι] (β : ℝ) (hc : IsCutoff c)
    (F : ι → Observable N) (h : ∀ i, Tame (F i)) :
    expectation (N := N) β c (fun U => ∑ i, F i U) =
      ∑ i, expectation (N := N) β c (F i) := by
  unfold expectation
  rw [← Finset.sum_div]
  congr 1
  change (∫ U, numerator β c (fun V => ∑ i, F i V) U ∂gaugeMeasure (N*2)) =
    ∑ i, ∫ U, numerator β c (F i) U ∂gaugeMeasure (N*2)
  rw [← integral_finsetSum Finset.univ (fun i _ => fine_integrable β hc (h i))]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [numerator,Finset.mul_sum,map_sum]

theorem weighted_expectation {ι : Type} [Fintype ι] (β : ℝ) (hc : IsCutoff c)
    (w : ι → ℂ) (F : ι → Observable N) (h : ∀ i, Tame (F i)) :
    expectation (N := N) β c (fun U => ∑ i, w i • F i U) =
      ∑ i, w i * expectation (N := N) β c (F i) := by
  rw [sum_expectation β hc (fun i U => w i • F i U) (fun i => tame_scale (h i) _)]
  simp only [scale_expectation]

theorem insertions_integrable (a β : ℝ) (hc : IsCutoff c)
    (Z : Matrix Paper.Field Paper.Field ℂ) (l : Fin k → Paper.Field)
    (f : Fin k → Space → ℂ) :
    Integrable (numerator β c (insertions (N := N) a Z l f)) (gaugeMeasure (N*2)) :=
  fine_integrable β hc (tame_insertions a Z l f)

end
end TargetReconstruction.UniformOrder
