import XuGap.WardMassOrderAdjusted

/-!
# An eighth-power interpolation with the geometric mean of the two endpoints
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea
open XuGap.WardResolvent
namespace XuGap.WardMassOrder

variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) {v : ℝ}

def bridge (β v h : ℝ) (U : Config n) :=
  Real.sqrt (weight β (step v h) U * weight β (step v (-h)) U)

theorem bridge_cont (e : Even n) (v h : ℝ) :
    Continuous (bridge (n := n) β v h) :=
  ((weight_cont _ _ e).mul (weight_cont _ _ e)).sqrt

theorem bridge_neg (v h : ℝ) : bridge β v (-h) U = bridge β v h U := by
  rw [bridge, bridge, neg_neg, mul_comm]

variable {h : ℝ}
theorem bridge_eight (e : Even n) (hs : small v h) :
    bridge β v h U ^ 8 = weight β v U ^ 8 *
      (row (tilt (origin U) v h) * row (-tilt (origin U) v h)) := by
  have hp := step_range hs
  have hn := step_range (small_neg hs)
  have hz := mul_nonneg (weight_nn β U e hp.1) (weight_nn β U e hn.1)
  rw [bridge, show 8 = 2*4 by decide, pow_mul, Real.sq_sqrt hz, mul_pow,
    step_four β U e hs.1 (central_lt hs) h hp.1 hp.2,
    step_four β U e hs.1 (central_lt hs) (-h) hn.1 hn.2,tilt_neg]
  ring

theorem bridge_floor (e : Even n) (hs : small v h) :
    weight β v U * Real.exp (-drag (tilt (origin U) v h)) ^ 8 ≤ bridge β v h U := by
  by_cases hu : gaugeDensity β U = 0
  · rw [weight,density,hu,zero_mul,zero_mul]
    exact Real.sqrt_nonneg _
  obtain ⟨ha,hb⟩ := spectrum β U hu
  apply le_of_pow_le_pow_left₀ (show 8 ≠ 0 by decide) (show 0 ≤ bridge β v h U from Real.sqrt_nonneg _)
  rw [bridge_eight β U e hs, mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (drag_le (tilt_cap hs.1 hs.2.2 ha hb)) (by positivity)

theorem interpolation (e : Even n) (hs : small v h) :
    adjusted β v h U ^ 8 ≤ weight β v U ^ 7 * bridge β v h U := by
  have hw := weight_nn β U e hs.1
  refine (pow_le_pow_left₀ (adjusted_nn β U e hs) (adjusted_le β U e hs) 8).trans ?_
  rw [mul_pow,show weight β v U ^ 8 = weight β v U ^ 7 * weight β v U by ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left (bridge_floor β U e hs) (by positivity)

#print axioms XuGap.WardMassOrder.bridge
#print axioms XuGap.WardMassOrder.bridge_cont
#print axioms XuGap.WardMassOrder.bridge_neg
#print axioms XuGap.WardMassOrder.bridge_eight
#print axioms XuGap.WardMassOrder.bridge_floor
#print axioms XuGap.WardMassOrder.interpolation

end XuGap.WardMassOrder
