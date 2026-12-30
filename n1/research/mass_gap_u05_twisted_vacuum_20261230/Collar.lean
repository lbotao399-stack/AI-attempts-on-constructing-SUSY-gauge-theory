import TwistedVacuum.Average
import XuGap.ActualU1GaugeContinuityU01

/-! The compact collar is an integral of rank-one kernels on the original Haar space. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01
variable {ι : Type} [Fintype ι]


def bump (x : SU2) : ℝ := cutoffBump (fundamental x)

theorem bump_cont : Continuous bump := cutoffBump_continuous.comp fundamental_continuous

theorem shifted (u v : SU2) :
    collar (fundamental (u⁻¹ * v)) = ∫ y : SU2, bump (u⁻¹ * y) * bump (v⁻¹ * y) ∂gaugeHaar := by
  let f (y : SU2) := bump (u⁻¹ * y) * bump (v⁻¹ * y)
  change _ = ∫ y, f y ∂gaugeHaar
  rw [← integral_mul_left_eq_self f u]
  unfold collar
  apply integral_congr_ae
  filter_upwards with y
  simp only [f, inv_mul_cancel_left, bump, ← fund_inv, ← fund_mul, mul_inv_rev, inv_inv, mul_assoc]

theorem collarGram (x : ι → SU2) :
    Multiplier (fun i j => collar (fundamental ((x i)⁻¹ * x j))) := by
  simp only [shifted]
  apply multiplier_integral (fun y i j => bump ((x i)⁻¹ * y) * bump ((x j)⁻¹ * y))
  · intro i j
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (bump_cont.comp (continuous_const.mul continuous_id)).mul
      (bump_cont.comp (continuous_const.mul continuous_id))
  · exact fun y => rankOne (fun i => bump ((x i)⁻¹ * y))

#print axioms TwistedVacuum.bump
#print axioms TwistedVacuum.bump_cont
#print axioms TwistedVacuum.shifted
#print axioms TwistedVacuum.collarGram

end TwistedVacuum
end
