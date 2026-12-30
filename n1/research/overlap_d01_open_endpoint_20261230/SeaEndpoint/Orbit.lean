import SeaEndpoint.Attainment
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Right translation rotates two coordinates of an adjoint row. On a compact group the orbital derivative has mean zero. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaEndpoint

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor

def turn (t : ℝ) : SU2 :=
  wheel (Real.cos (t/2)) (Real.sin (t/2)) (Real.cos_sq_add_sin_sq _)

theorem turn_zero (a : Fin 3) (u : SU2) (t : ℝ) :
    channel a 0 (u * turn t) = channel a 0 u * Real.cos t - channel a 1 u * Real.sin t := by
  have hc : Real.cos t = Real.cos (t/2)^2 - Real.sin (t/2)^2 :=
    by simpa only [show 2 * (t/2) = t by ring] using Real.cos_two_mul' (t/2)
  have hd : Real.sin t = 2 * Real.sin (t/2) * Real.cos (t/2) :=
    by simpa only [show 2 * (t/2) = t by ring] using Real.sin_two_mul (t/2)
  simp [channel,turn,color_sum,Fin.sum_univ_three,first_column,hc,hd]
  ring

theorem turn_one (a : Fin 3) (u : SU2) (t : ℝ) :
    channel a 1 (u * turn t) = channel a 0 u * Real.sin t + channel a 1 u * Real.cos t := by
  have hc : Real.cos t = Real.cos (t/2)^2 - Real.sin (t/2)^2 :=
    by simpa only [show 2 * (t/2) = t by ring] using Real.cos_two_mul' (t/2)
  have hd : Real.sin t = 2 * Real.sin (t/2) * Real.cos (t/2) :=
    by simpa only [show 2 * (t/2) = t by ring] using Real.sin_two_mul (t/2)
  simp [channel,turn,color_sum,Fin.sum_univ_three,second_column,hc,hd]
  ring_nf
  simp

theorem orbit_mean {F G : SU2 → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ (u : SU2) (t : ℝ), HasDerivAt (fun r => F (u * turn r)) (G (u * turn t)) t) :
    (∫ u, G u ∂gaugeHaar) = 0 := by
  obtain ⟨r,hr⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  have e := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t u => F (u * turn t)) (F':=fun t u => G (u * turn t))
    (μ:=gaugeHaar) (x₀:=(0:ℝ)) (bound:=fun _ => r) zero_lt_one
    (Filter.Eventually.of_forall fun _ =>
      (hF.comp (continuous_id.mul continuous_const)).aestronglyMeasurable)
    (cont_int (hF.comp (continuous_id.mul continuous_const)))
    (hG.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u t _ => hr _ (Set.mem_univ _))
    (integrable_const _) (Filter.Eventually.of_forall fun u t _ => h u t)
  have ee := e.2
  simp_rw [right_law] at ee
  exact ee.unique (hasDerivAt_const _ _)

#print axioms XuGap.SeaEndpoint.turn
#print axioms XuGap.SeaEndpoint.turn_zero
#print axioms XuGap.SeaEndpoint.turn_one
#print axioms XuGap.SeaEndpoint.orbit_mean

end XuGap.SeaEndpoint
