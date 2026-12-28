import XuGap.ActualGraphEffectOrbit
import XuGap.AverageOperator
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)
theorem actualAverage_transport (y : Momentum) (s : ℝ) (E : H →L[ℂ] H) (f : TimeTest) :
    T.transport y (T.average s E f) = T.average s (T.transport y E) f := by
  apply ContinuousLinearMap.ext
  intro v
  rw [T.transport_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,T.average_apply,
    ← (T.move y).integral_comp_comm (T.average_int s E f (T.move (-y) v)),T.average_apply]
  apply integral_congr_ae
  filter_upwards with a
  rw [map_smul]
  congr 1
  change T.transport y (T.timeOrbit s E a) v=T.timeOrbit s (T.transport y E) a v
  rw [JointSpectrum.timeOrbit,JointSpectrum.timeOrbit,← T.transport_add,← T.transport_add,add_comm]

theorem actualSmoothedGraph_shift (y : Momentum) (s t : ℝ) (f : TimeTest)
    (F G F' G' : Module.End ℂ T.resolution.smooth)
    (h : ∀ x y : T.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(G y:H)⟫_ℂ)
    (h' : ∀ x y : T.resolution.smooth, ⟪(F' x:H),(y:H)⟫_ℂ=⟪(x:H),(G' y:H)⟫_ℂ)
    (hforward : ∀ x : T.resolution.smooth, (F' (T.translate y x):H)=T.move y (F x:H))
    (hback : ∀ x : T.resolution.smooth, (F (T.translate (-y) x):H)=T.move (-y) (F' x:H)) :
    T.transport y (T.average s ((actualFieldGraph T.resolution.smooth F G T.resolution.dense h).effect t) f) =
      T.average s ((actualFieldGraph T.resolution.smooth F' G' T.resolution.dense h').effect t) f := by
  rw [actualAverage_transport,actualGraphEffect_orbit T y F G F' G' h h' hforward hback]
#print axioms XuGap.actualAverage_transport
#print axioms XuGap.actualSmoothedGraph_shift
end XuGap
