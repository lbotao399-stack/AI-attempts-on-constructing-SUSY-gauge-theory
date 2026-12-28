import TraceDifference

/-!
# Pulling an angular exceptional set back to a translated ball

Use the given radial probability itself. Working in four variables
instead of a surface chart costs a fourth power of the scale.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

theorem radial_exception (E : Set Momentum) :
    volume (radial ⁻¹' E ∩ ball (0:Momentum) 1) ≤
      volume (ball (0:Momentum) 1) * direction_law E := by
  let μ : Measure Momentum := (volume (ball (0:Momentum) 1))⁻¹ • volume.restrict (ball 0 1)
  have h : MeasurePreserving radial μ direction_law := ⟨radial_measurable,rfl⟩
  have b := h.measure_preimage_le E
  have a := mul_le_mul_of_nonneg_left b (zero_le (volume (ball (0:Momentum) 1)))
  change volume _ * (((volume (ball (0:Momentum) 1))⁻¹ •
    volume.restrict (ball 0 1) : Measure Momentum) (radial ⁻¹' E)) ≤ _ at a
  rw [Measure.smul_apply,smul_eq_mul,← mul_assoc,
    ENNReal.mul_inv_cancel (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne,
    one_mul,Measure.restrict_apply' measurableSet_ball] at a
  exact a

def trace_bad (x : Momentum) (s : ℝ) (E : Set Momentum) : Set Momentum :=
  {v | v ∈ ball (0:Momentum) 1 ∧ radial (x+s • v) ∈ E}

theorem trace_volume {x : Momentum} (hx : ‖x‖ = 1/2)
    {s : ℝ} (hp : 0 < s) (hs : s ≤ 1/2) (E : Set Momentum) :
    volume.real (trace_bad x s E) ≤
      (s^4)⁻¹ * (volume.real (ball (0:Momentum) 1) * direction_law.real E) := by
  let F := radial ⁻¹' E ∩ ball (0:Momentum) 1
  have sub : trace_bad x s E ⊆ (fun v : Momentum => s • v) ⁻¹' ((x + ·) ⁻¹' F) := by
    intro v h
    refine ⟨h.2,?_⟩
    have hn : ‖v‖ < 1 := by simpa only [mem_ball,dist_zero_right] using h.1
    rw [mem_ball,dist_zero_right]
    exact (norm_add_le _ _).trans_lt (by
      rw [hx,norm_smul,Real.norm_of_nonneg hp.le]; nlinarith)
  let c := ENNReal.ofReal ((s^4)⁻¹)
  have a : MeasurePreserving (fun v : Momentum => s • v) volume
      (c • (volume : Measure Momentum)) := by
    refine ⟨measurable_const.smul measurable_id,?_⟩
    rw [Measure.map_addHaar_smul volume hp.ne',show Module.finrank ℝ Momentum = 4 by
      simp [Momentum,finrank_euclideanSpace],abs_of_pos (by positivity)]
  have b := (measure_mono sub).trans (a.measure_preimage_le _)
  rw [Measure.smul_apply,smul_eq_mul,measure_preimage_add] at b
  have k := b.trans (mul_le_mul_of_nonneg_left (radial_exception E) (zero_le c))
  letI := direction_prob
  have fin : c * (volume (ball (0:Momentum) 1) * direction_law E) ≠ ⊤ := by
    unfold c
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top measure_ball_lt_top.ne (measure_ne_top _ _))
  have e := ENNReal.toReal_mono fin k
  rwa [ENNReal.toReal_mul,ENNReal.toReal_mul,show c.toReal = (s^4)⁻¹ by
    exact ENNReal.toReal_ofReal (by positivity)] at e

#print axioms XuGap.EnergyUnits.radial_exception
#print axioms XuGap.EnergyUnits.trace_volume

end EnergyUnits
end XuGap
