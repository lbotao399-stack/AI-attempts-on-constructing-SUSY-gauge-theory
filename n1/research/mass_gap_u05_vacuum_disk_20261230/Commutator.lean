import SeaDisk.Chirality

/-! The Wilson stencil forces a quantitative deficit in the singular values of overlap. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01
open XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
open TwistedVacuum ThermalWords BoundaryWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {μ ν : Fin 4} {i j : Slot n} {x y : Site n}

theorem squareSum_chir (U : Config n) :
    squareSum (chir-polarity (wilsonH U)) = 4*squareSum (1-overlap U) := by
  rw [chir_difference]
  let D := chir * (1-overlap U)
  have t := squareSum_parallelogram D D
  have u : star (chir (n:=n)) * chir = 1 := by rw [actual_chir_star,actual_chir_sq]
  have s : squareSum D = squareSum (1-overlap U) := squareSum_unitary u _
  have z : squareSum (0:Op n) = 0 := by simp [squareSum]
  rw [sub_self,z,s,add_zero] at t
  exact t.trans (by ring)

theorem commutator_bound (h : gaugeDensity β U ≠ 0) :
    squareSum (star (wilsonX U) - wilsonX U) ≤ 796 * squareSum (1-overlap U) := by
  rw [← skew_identity h]
  refine (skew_sum _).trans ((mul_le_mul_of_nonneg_left (squareSum_product _ _)
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
  rw [squareSum_chir]
  have t := mul_le_mul_of_nonneg_right (actual_wilson_norm_bound β U h)
    (squareSum_nn (1-overlap U))
  linarith

#print axioms SeaDisk.squareSum_chir
#print axioms SeaDisk.commutator_bound

end SeaDisk
end
