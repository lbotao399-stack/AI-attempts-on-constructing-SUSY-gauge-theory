import XuGap.ActualSmoothedGraphShift
import XuGap.PhysicalBand
noncomputable section
open MeasureTheory Filter Topology
open scoped SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)
theorem actualMoving_average (E r : ℝ) (he : 0 ≤ E) (A : H →L[ℂ] H) (f : TimeTest) (x : Momentum) :
    T.moving (T.average r A f) E r x = ∫ t, f t • T.moving A E r (t • axis 0+x) := by
  have hI : Integrable (fun t => f t • T.moving A E r (t • axis 0+x)) := by
    obtain ⟨M,hM⟩ := (T.moving_regular A he r).bdd
    exact smear_integrable volume f ((T.moving_regular A he r).cont.comp
      ((continuous_id.smul continuous_const).add continuous_const)) (fun _ => hM _)
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.integral_apply hI,JointSpectrum.moving,T.transport_cut,
    actualAverage_transport]
  change T.cut E (T.average r (T.transport (r • x) A) f (T.cut E v)) = _
  rw [T.average_apply,← (T.cut E).integral_comp_comm (T.average_int r (T.transport (r • x) A) f _)]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_smul]
  congr 1
  change compressed (T.cut E) (T.timeOrbit r (T.transport (r • x) A) t) v =
    T.moving A E r (t • axis 0+x) v
  rw [JointSpectrum.timeOrbit,← T.transport_add,JointSpectrum.moving,T.transport_cut]
  congr 2
  rw [smul_add,smul_smul,mul_comm]
#print axioms XuGap.actualMoving_average
end XuGap
