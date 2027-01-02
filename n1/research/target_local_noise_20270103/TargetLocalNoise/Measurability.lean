import TargetLocalNoise.Continuity

/-! For finite-dimensional tests, sections of the value suffice. Measurability of every derivative follows by differences along a finite basis. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {U : Set E} {F : Ω → E → Y} {b : Ω → ℝ}
theorem measured_direction (ho : IsOpen U)
    (hm : ∀ x ∈ U, AEStronglyMeasurable (fun w => F w x) μ)
    {x : E} (hx : x ∈ U) (hd : ∀ᵐ w ∂μ, DifferentiableAt ℝ (F w) x) (v : E) :
    AEStronglyMeasurable (fun w => fderiv ℝ (F w) x v) μ := by
  classical
  let D := fun (t : ℝ) (w : Ω) =>
    if x + t • v ∈ U then t⁻¹ • (F w (x+t • v) - F w x) else 0
  have hD (t : ℝ) : AEStronglyMeasurable (D t) μ := by
    by_cases h : x + t • v ∈ U
    · simpa only [D,if_pos h] using! ((hm _ h).sub (hm x hx)).const_smul t⁻¹
    · simp only [D,if_neg h]
      exact aestronglyMeasurable_const
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ)) hD ?_
  have ht : Tendsto (fun t : ℝ => x+t • v) (𝓝[≠] 0) (𝓝 x) := by
    have c : Continuous (fun t : ℝ => x+t • v) := by fun_prop
    simpa using (c.tendsto 0).mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [hd] with w hw
  refine (hw.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.congr' ?_
  filter_upwards [ht (ho.mem_nhds hx)] with t he
  exact (if_pos he).symm

theorem measured_map [FiniteDimensional ℝ E] {D : Ω → E →L[ℝ] Y}
    (hm : ∀ v, AEStronglyMeasurable (fun w => D w v) μ) :
    AEStronglyMeasurable D μ := by
  let e := Module.finBasis ℝ E
  let L := fun i => ContinuousLinearMap.smulRightL ℝ E Y ((e.coord i).toContinuousLinearMap)
  have h : D = fun w => ∑ i, L i (D w (e i)) := by
    funext w
    ext v
    rw [sum_apply]
    have q := congrArg (D w) (e.sum_repr v)
    rw [map_sum] at q
    simp only [map_smul] at q
    exact q.symm
  rw [h]
  exact Finset.univ.aestronglyMeasurable_fun_sum fun i _ =>
    (L i).continuous.comp_aestronglyMeasurable (hm (e i))

end
end TargetLocalNoise

#print axioms TargetLocalNoise.measured_direction
#print axioms TargetLocalNoise.measured_map
