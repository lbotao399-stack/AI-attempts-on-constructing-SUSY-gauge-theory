import SpcJets

/-! A countable product records the weighted compact derivatives and their global bounds. -/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff SchwartzMap
open GoT
namespace SectorSeparable

theorem jet_continuous (r k n : ℕ) : Continuous (jet r k n) := by
  letI := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) (r : ℝ))
  apply continuous_iff_continuousAt.mpr
  intro f
  change Tendsto (jet r k n) (𝓝 f) (𝓝 (jet r k n f))
  refine (Metric.tendsto_nhds (u := jet r k n) (a := jet r k n f) (f := 𝓝 f)).mpr ?_
  intro ε he
  have g := ((schwartz_withSeminorms ℂ E4 ℂ).tendsto_nhds id f).mp
    (show Tendsto id (𝓝 f) (𝓝 f) from tendsto_id) (k,n) ε he
  filter_upwards [g] with h hh
  refine (dist_eq_norm (jet r k n h) (jet r k n f)).trans_lt ?_
  rw [← jet_sub]
  refine lt_of_le_of_lt ?_ hh
  apply (ContinuousMap.norm_le _ (apply_nonneg _ _)).mpr
  intro x
  rw [jet_norm]
  exact SchwartzMap.le_seminorm ℂ k n _ _

def coordinates (f : Test) : ∀ i : ℕ × ℕ × ℕ,
    ℝ × C(↥(Metric.closedBall (0 : E4) (i.1 : ℝ)), E4 [×i.2.2]→L[ℝ] ℂ) :=
  fun i => (SchwartzMap.seminorm ℂ i.2.1 i.2.2 f,jet i.1 i.2.1 i.2.2 f)

theorem coordinates_continuous : Continuous coordinates := by
  refine continuous_pi fun i => ?_
  exact ((schwartz_withSeminorms ℂ E4 ℂ).continuous_seminorm i.2).prodMk
    (jet_continuous i.1 i.2.1 i.2.2)

theorem coordinates_second : SecondCountableTopology (∀ i : ℕ × ℕ × ℕ,
    ℝ × C(↥(Metric.closedBall (0 : E4) (i.1 : ℝ)), E4 [×i.2.2]→L[ℝ] ℂ)) := by
  letI (n : ℕ) : SecondCountableTopology (E4 [×n]→L[ℝ] ℂ) := jet_space n
  letI (r : ℕ) : CompactSpace ↥(Metric.closedBall (0 : E4) (r : ℝ)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  infer_instance

#print axioms SectorSeparable.jet_continuous
#print axioms SectorSeparable.coordinates
#print axioms SectorSeparable.coordinates_continuous
#print axioms SectorSeparable.coordinates_second
end SectorSeparable
