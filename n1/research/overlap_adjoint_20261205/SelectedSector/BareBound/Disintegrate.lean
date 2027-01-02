import BareBound.Probability

/-! Under the interacting vacuum, the same measurable coordinates split off an independent product Haar tree. The statement concerns the full measure, including null sets. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
variable {l p k : ℕ} [NeZero l] [NeZero p]
    (σ : Site p → Equiv.Perm (Fin 4)) (odd : l = 2*(l/2)+1)
    (β m : ℝ) (F : Config (l*p) → Fin k → Slot (l*p) → ℂ)
open TreePaths (edges slice haar retained)
open WeightedTree (partition)
open scoped ENNReal
variable (g : 2 ≤ l*p) (e : Even (l*p)) (h : 0 ≤ m) (hm : m ≤ 1)

open WeightedTree (coordinates)
include odd in
theorem split :
    MeasurePreserving (coordinates σ odd) (full (l*p) β m)
      ((haar (edges σ l)).prod (marginal σ β m l)) := by
  haveI := TreePaths.probability (retained (edges σ l))
  have b := (density_measurable σ β m l).ennreal_ofReal
  rw [marginal,prod_withDensity_right b]
  apply change_measure (WeightedTree.product σ odd) (b.comp measurable_snd)
  intro A
  change ENNReal.ofReal ((partition β m A).re / _) =
    ENNReal.ofReal ((partition β m (slice (edges σ l) (TreePaths.readback σ A))).re / _)
  rw [TreePaths.evaluate σ A odd (WeightedTree.partition_fixed β m)]

include odd in
theorem projected : MeasurePreserving (fun A => TreePaths.readback σ A)
    (full (l*p) β m) (marginal σ β m l) := by
  apply change_measure (TreePaths.marginal σ l) (density_measurable σ β m l).ennreal_ofReal
  intro A
  unfold density
  rw [TreePaths.evaluate σ A odd (WeightedTree.partition_fixed β m)]

include σ odd g e h hm in
theorem probability_full : IsProbabilityMeasure (full (l*p) β m) := by
  haveI := probability σ odd β m g e h hm
  have a := projected σ odd β m
  constructor
  have t : (full (l*p) β m) (Set.univ) = (marginal σ β m l) (Set.univ) := by
    rw [← a.map_eq,Measure.map_apply a.measurable MeasurableSet.univ,Set.preimage_univ]
  rw [t,measure_univ]

end
end XuGap.BareBound
#print axioms XuGap.BareBound.split
#print axioms XuGap.BareBound.projected
#print axioms XuGap.BareBound.probability_full
