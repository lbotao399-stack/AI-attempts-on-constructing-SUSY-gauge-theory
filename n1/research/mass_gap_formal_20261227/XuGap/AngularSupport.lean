import XuGap.UniformAngle

/-!
# Full support of the angular probability
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

theorem radialDirection_cont {w : Momentum} (h : w ≠ 0) : ContinuousAt radialDirection w := by
  apply tendsto_subtype_rng.mpr
  change Tendsto rayVector (𝓝 w) (𝓝 (rayVector w))
  have a := (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr h)).smul continuousAt_id
  rw [rayVector,if_neg h]
  apply a.congr'
  filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds
    (show id w ≠ (0 : Momentum) from h)] with x hx
  exact (if_neg (show x ≠ 0 from hx)).symm

theorem radialDirection_half (ω : UnitSphere₃) :
    ‖(1/2:ℝ) • ω.val‖ = 1/2 ∧ radialDirection ((1/2:ℝ) • ω.val) = ω := by
  have h : ‖(1/2:ℝ) • ω.val‖ = 1/2 := by
    rw [norm_smul,ω.property,Real.norm_of_nonneg (by norm_num),mul_one]
  refine ⟨h,Subtype.ext ?_⟩
  change rayVector _ = _
  have a : (1/2:ℝ) • ω.val ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)
  rw [rayVector,if_neg a,h,inv_smul_smul₀ (by norm_num : (1/2:ℝ) ≠ 0)]

theorem angularProbability_support : angularProbability.IsOpenPosMeasure := by
  letI : OpensMeasurableSpace UnitSphere₃ :=
    Subtype.opensMeasurableSpace {w : Momentum | ‖w‖ = 1}
  constructor
  rintro U hu ⟨ω,hω⟩
  obtain ⟨a,b⟩ := radialDirection_half ω
  let x := (1/2:ℝ) • ω.val
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (a.trans_ne (by norm_num))
  have hm : x ∈ Metric.ball (0:Momentum) 1 := by
    rw [Metric.mem_ball,dist_zero_right,a]
    norm_num
  rw [angularProbability,Measure.smul_apply,smul_eq_mul,Measure.map_apply
    radialDirection_measurable hu.measurableSet,ballVolume,
    Measure.restrict_apply (hu.measurableSet.preimage radialDirection_measurable)]
  apply mul_ne_zero (ENNReal.inv_ne_zero.mpr ballVolume_finite.ne)
  exact (volume.measure_pos_of_mem_nhds (inter_mem
    ((radialDirection_cont hx).preimage_mem_nhds (hu.mem_nhds (b.symm ▸ hω)))
    (Metric.isOpen_ball.mem_nhds hm))).ne'

#print axioms XuGap.radialDirection_cont
#print axioms XuGap.radialDirection_half
#print axioms XuGap.angularProbability_support

end XuGap
