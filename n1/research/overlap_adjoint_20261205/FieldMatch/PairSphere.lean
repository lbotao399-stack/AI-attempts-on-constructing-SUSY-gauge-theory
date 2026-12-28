import EuclideanEnds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The angular probability in four Euclidean dimensions

Use the radial image of normalized volume on the unit ball.
All orthogonal rotations preserve it. Equal times have measure zero.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400

def radial (x : Momentum) := ‖x‖⁻¹ • x

theorem radial_measurable : Measurable radial :=
  measurable_id.norm.inv.smul measurable_id

def direction_law : Measure Momentum :=
  Measure.map radial ((volume (ball (0:Momentum) 1))⁻¹ • volume.restrict (ball 0 1))

theorem direction_prob : IsProbabilityMeasure direction_law := by
  constructor
  rw [direction_law,Measure.map_apply radial_measurable MeasurableSet.univ,preimage_univ,
    Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne

theorem direction_invariant (g : Momentum ≃ₗᵢ[ℝ] Momentum) :
    direction_law.map g = direction_law := by
  have h : g ⁻¹' ball (0:Momentum) 1 = ball 0 1 := by
    ext x
    simp [Metric.mem_ball]
  have hv : (volume.restrict (ball (0:Momentum) 1)).map g =
      volume.restrict (ball 0 1) := by
    have a := Measure.restrict_map (μ := (volume : Measure Momentum))
      g.continuous.measurable (measurableSet_ball (x := (0:Momentum)) (ε := 1))
    rw [g.measurePreserving.map_eq,h] at a
    exact a.symm
  have hr : g ∘ radial = radial ∘ g := by
    funext x
    simp [radial]
  rw [direction_law,Measure.map_map g.continuous.measurable radial_measurable,hr,
    ← Measure.map_map radial_measurable g.continuous.measurable,
    Measure.map_smul,hv]

theorem time_not_zero : ∀ᵐ w : Momentum ∂volume, w 0 ≠ 0 := by
  let k := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap
  have h : k ≠ ⊤ := by
    intro he
    have a : EuclideanSpace.single (0:Fin 4) (1:ℝ) ∈ k := he.symm ▸ Submodule.mem_top
    change (EuclideanSpace.single (0:Fin 4) (1:ℝ)) 0 = 0 at a
    simp at a
  rw [ae_iff]
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume k h)
  exact fun x hx => not_not.mp hx

theorem direction_support : ∀ᵐ w ∂direction_law, ‖w‖ = 1 ∧ w 0 ≠ 0 := by
  have hm : MeasurableSet {w : Momentum | ‖w‖ = 1 ∧ w 0 ≠ 0} :=
    (measurableSet_eq_fun measurable_id.norm measurable_const).inter
      (measurableSet_eq_fun (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 4)).measurable
        measurable_const).compl
  rw [direction_law,ae_map_iff radial_measurable.aemeasurable hm]
  apply Measure.ae_smul_measure
  apply ae_restrict_of_ae
  filter_upwards [time_not_zero] with w hw
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hw (h ▸ rfl))
  constructor
  · rw [radial,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hn]
  change ‖w‖⁻¹ * w 0 ≠ 0
  exact mul_ne_zero (inv_ne_zero hn) hw

#print axioms XuGap.EnergyUnits.radial_measurable
#print axioms XuGap.EnergyUnits.direction_prob
#print axioms XuGap.EnergyUnits.direction_invariant
#print axioms XuGap.EnergyUnits.time_not_zero
#print axioms XuGap.EnergyUnits.direction_support
end EnergyUnits
end XuGap
